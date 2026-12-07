import F06FormalEconLab.Ch4.NortheastDiskCore
import F06FormalEconLab.Ch4.ProOpen2NEDiskClosures
import F06FormalEconLab.Ch2.VariationalGrounding
import Mathlib.Analysis.Calculus.IteratedDeriv.Defs

namespace F06FormalEconLab.Ch4
open MeasureTheory
open F06FormalEconLab.Ch2

/-- Generalized Chapter 4.5 minimizer package valid for ALL `a ≥ 0`
(explicitly covering `a = 0` alongside `a > 0`), strictly independent of §4.4 `C^{1,1}`. -/
structure Ch45MinimizerAt (a : ℝ) where
  ha : 0 ≤ a
  v : ℝ × ℝ → ℝ
  hNonneg : ∀ y ∈ unitClosedSquare, 0 ≤ v y
  hConv : ConvexOn ℝ unitClosedSquare v
  hSymm : ∀ y ∈ unitClosedSquare, v (y.2, y.1) = v y
  hMono : ∀ y y' : ℝ × ℝ, y ∈ unitClosedSquare → y' ∈ unitClosedSquare →
    y.1 ≤ y'.1 → y.2 ≤ y'.2 → v y ≤ v y'
  hCont : ContinuousOn v unitClosedSquare
  hLip : IsLipschitzOnSquare v
  hUpperSlope : ∀ x y : ℝ × ℝ, x ∈ unitClosedSquare → y ∈ unitClosedSquare →
    x.1 ≤ y.1 → x.2 ≤ y.2 → v y - v x ≤ (a + 1) * ((y.1 - x.1) + (y.2 - x.2))
  hMinimizer : ∀ φ : ℝ × ℝ → ℝ,
    ConvexOn ℝ unitClosedSquare φ → ContinuousOn φ unitClosedSquare → IsLipschitzOnSquare φ →
    (∀ y ∈ unitClosedSquare, 0 ≤ φ y) → rochetChoneJ a v ≤ rochetChoneJ a φ
  hIBP_MaxPerturb : ∀ (P g₁ g₂ : ℝ × ℝ → ℝ),
    ConvexOn ℝ unitClosedSquare P → ContinuousOn P unitClosedSquare → IsLipschitzOnSquare P →
    ContinuousOn g₁ unitClosedSquare → ContinuousOn g₂ unitClosedSquare →
    (∀ y ∈ unitOpenSquare, v y < P y →
      HasFDerivAt P (g₁ y • ContinuousLinearMap.fst ℝ ℝ ℝ + g₂ y • ContinuousLinearMap.snd ℝ ℝ ℝ) y ∧
      ∃ d₁ d₂ : ℝ, HasDerivAt (fun t => g₁ (t, y.2)) d₁ y.1 ∧
        HasDerivAt (fun t => g₂ (y.1, t)) d₂ y.2 ∧ d₁ + d₂ = 3) →
    let v_max := fun y => max (v y) (P y)
    rcFirstVarOn unitOpenSquare a v_max v_max - rcFirstVarOn unitOpenSquare a v_max v =
      (∫ y₂ in (0 : ℝ)..1, (g₁ (1, y₂) - (a + 1)) * max (P (1, y₂) - v (1, y₂)) 0) +
      (∫ y₂ in (0 : ℝ)..1, (a - g₁ (0, y₂)) * max (P (0, y₂) - v (0, y₂)) 0) +
      (∫ y₁ in (0 : ℝ)..1, (g₂ (y₁, 1) - (a + 1)) * max (P (y₁, 1) - v (y₁, 1)) 0) +
      (∫ y₁ in (0 : ℝ)..1, (a - g₂ (y₁, 0)) * max (P (y₁, 0) - v (y₁, 0)) 0)
  hRCIntegrable : ∀ φ : ℝ × ℝ → ℝ,
    ConvexOn ℝ unitClosedSquare φ → ContinuousOn φ unitClosedSquare → IsLipschitzOnSquare φ →
    RCIntegrablePair unitOpenSquare a v φ
  hZeroGradRigidity : ∀ (u φ : ℝ × ℝ → ℝ), IsLipschitzOnSquare u → IsLipschitzOnSquare φ →
    dirichletDiffOn unitOpenSquare u φ = 0 → ∃ c₀ : ℝ, ∀ y ∈ unitClosedSquare, φ y = u y + c₀

/-- Canonical embedding of `M : Ch2OriginalModel` at any `a > 0` (supplied with `hUpperSlope`)
into `Ch45MinimizerAt a`, independent of §4.4 upper-edge `C^{1,1}`. -/
def Ch45MinimizerAt.ofCh2OriginalModel (M : Ch2OriginalModel) {a : ℝ} (ha : 0 < a)
    (hUpperSlope : ∀ x y : ℝ × ℝ, x ∈ unitClosedSquare → y ∈ unitClosedSquare →
      x.1 ≤ y.1 → x.2 ≤ y.2 → M.v a y - M.v a x ≤ (a + 1) * ((y.1 - x.1) + (y.2 - x.2))) :
    Ch45MinimizerAt a where
  ha := ha.le
  v := M.v a
  hNonneg := M.hNonneg a ha
  hConv := M.hConv a ha
  hSymm := M.hSymm a ha
  hMono := M.hMono a ha
  hCont := M.hCont a ha
  hLip := M.hLip a ha
  hUpperSlope := hUpperSlope
  hMinimizer := M.hRCMinimizer a ha
  hIBP_MaxPerturb P g₁ g₂ hPc hPcont hPlip hg1 hg2 hDiv :=
    M.hIBP_MaxPerturb a P g₁ g₂ ha hPc hPcont hPlip hg1 hg2 hDiv
  hRCIntegrable φ hφc hφcont hφlip :=
    M.hRCIntegrable unitOpenSquare Set.Subset.rfl (isOpen_Ioo.prod isOpen_Ioo).measurableSet a ha.le
      (M.v a) φ (M.hConv a ha) (M.hCont a ha) (M.hLip a ha) hφc hφcont hφlip
  hZeroGradRigidity u φ hu hφ hd := by
    have hcl : closure unitOpenSquare = unitClosedSquare := by
      change closure (Set.Ioo (0 : ℝ) 1 ×ˢ Set.Ioo (0 : ℝ) 1) = Set.Icc 0 1 ×ˢ Set.Icc 0 1
      rw [closure_prod_eq, closure_Ioo (by norm_num : (0 : ℝ) ≠ 1)]
    rw [← hcl]
    exact M.hZeroGradRigidity unitOpenSquare (isOpen_Ioo.prod isOpen_Ioo)
      (convex_Ioo (0 : ℝ) 1 |>.prod (convex_Ioo (0 : ℝ) 1)).isPreconnected Set.Subset.rfl u φ hu hφ hd

/-- Concrete high-product region `G = {y ∈ Q | a < ∂₁v(y) ∧ a < ∂₂v(y)}`. -/
def highProductRegion (v : ℝ × ℝ → ℝ) (a : ℝ) : Set (ℝ × ℝ) :=
  {y ∈ unitOpenSquare | a < (grad2D v y).1 ∧ a < (grad2D v y).2}

/-- Concrete interior-only maximal radius `R(a) = sup {r ∈ (0, 1] | D_r ⊆ G}` (`Section 4` of Proof B). -/
noncomputable def neMaxRadius (v : ℝ × ℝ → ℝ) (a : ℝ) : ℝ :=
  sSup {r ∈ Set.Ioc (0 : ℝ) 1 | neQuarterDisk r ⊆ highProductRegion v a}

/-- Reflected negative-quadrant function `F̃(x) = F_-(-|x₁|, -|x₂|)` on `|x| < R`. -/
noncomputable def neReflectedF (v : ℝ × ℝ → ℝ) (a : ℝ) (x : ℝ × ℝ) : ℝ :=
  v (1 - |x.1|, 1 - |x.2|) + (a + 1) * (|x.1| + |x.2|)

/-- Harmonic remainder `H(x) = F̃(x) - (3/4)|x|²`. -/
noncomputable def neHarmonicH (v : ℝ × ℝ → ℝ) (a : ℝ) (x : ℝ × ℝ) : ℝ :=
  neReflectedF v a x - (3 / 4 : ℝ) * (x.1 ^ 2 + x.2 ^ 2)

/-- Analytic Poisson extension `v_ext(e + x) = F̃(x) + (a + 1)(x₁ + x₂)` around `e = (1, 1)`. -/
noncomputable def nePoissonExt (v : ℝ × ℝ → ℝ) (a : ℝ) (y : ℝ × ℝ) : ℝ :=
  neReflectedF v a (y.1 - 1, y.2 - 1) + (a + 1) * ((y.1 - 1) + (y.2 - 1))

/-- Measurable height selector `τ(b) = min argmin_{0 ≤ s ≤ 1} {v(1, s) - b s}` (`Section 3` of Proof B). -/
noncomputable def saturatedEastHeight (v : ℝ × ℝ → ℝ) (b : ℝ) : ℝ :=
  sInf {s ∈ Set.Icc (0 : ℝ) 1 | ∀ t ∈ Set.Icc (0 : ℝ) 1, v (1, s) - b * s ≤ v (1, t) - b * t}

/-- Proof B's explicit cap competitor `H(y) = c₀ + p⋅y + (3/2) max((y - z)⋅n + ε, 0)²` (`Section 2`). -/
noncomputable def capPerturb (c₀ : ℝ) (p z n : ℝ × ℝ) (ε : ℝ) (y : ℝ × ℝ) : ℝ :=
  c₀ + p.1 * y.1 + p.2 * y.2 + (3 / 2) * (max ((y.1 - z.1) * n.1 + (y.2 - z.2) * n.2 + ε) 0) ^ 2

private lemma hinge_sq_hasDerivAt (u : ℝ) :
    HasDerivAt (fun s : ℝ => (3 / 2 : ℝ) * (max s 0) ^ 2) (3 * max u 0) u := by
  by_cases hu : 0 < u
  · rw [show (3 : ℝ) * max u 0 = (3 / 2 : ℝ) * (2 * u) by rw [max_eq_left hu.le]; ring]
    have hd : HasDerivAt (fun s : ℝ => (3 / 2 : ℝ) * s ^ 2) ((3 / 2 : ℝ) * (2 * u)) u :=
      (((hasDerivAt_id u).pow 2).const_mul (3 / 2 : ℝ)).congr_deriv (by simp)
    refine hd.congr_of_eventuallyEq ?_
    have ho : IsOpen (Set.Ioi (0 : ℝ)) := isOpen_Ioi
    filter_upwards [ho.mem_nhds hu] with s hs
    rw [max_eq_left (Set.mem_Ioi.mp hs).le]
  · by_cases hun : u < 0
    · have hd : HasDerivAt (fun _ : ℝ => (0 : ℝ)) 0 u := hasDerivAt_const u 0
      rw [show (3 : ℝ) * max u 0 = 0 by simp [hun.le]]
      refine hd.congr_of_eventuallyEq ?_
      have ho : IsOpen (Set.Iio (0 : ℝ)) := isOpen_Iio
      filter_upwards [ho.mem_nhds hun] with s hs
      rw [max_eq_right (Set.mem_Iio.mp hs).le]; simp
    · have hu0 : u = 0 := le_antisymm (not_lt.mp hu) (not_lt.mp hun)
      subst hu0
      simp only [le_refl, max_eq_right, mul_zero]
      rw [hasDerivAt_iff_isLittleO, Asymptotics.isLittleO_iff]
      intro ε hε
      apply Metric.eventually_nhds_iff_ball.mpr
      refine ⟨ε / 2, half_pos hε, fun s hs => ?_⟩
      rw [Metric.mem_ball, dist_zero_right, Real.norm_eq_abs] at hs
      have hmax : (max s 0) ^ 2 ≤ s ^ 2 := by
        rcases le_total 0 s with h | h
        · rw [max_eq_left h]
        · rw [max_eq_right h]; simp [sq_nonneg s]
      have hm : (3 / 2 : ℝ) * (max s 0) ^ 2 ≥ 0 := mul_nonneg (by norm_num) (sq_nonneg _)
      rw [Real.norm_eq_abs, Real.norm_eq_abs, max_self, zero_pow two_ne_zero, mul_zero,
        sub_zero, smul_eq_mul, mul_zero, sub_zero, sub_zero, abs_of_nonneg hm]
      calc (3 / 2 : ℝ) * (max s 0) ^ 2 ≤ (3 / 2 : ℝ) * s ^ 2 := by gcongr
        _ = (3 / 2 : ℝ) * (|s| * |s|) := by rw [← sq_abs s, sq]
        _ ≤ (3 / 2 : ℝ) * ((ε / 2) * |s|) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hs.le (abs_nonneg s)) (by norm_num)
        _ ≤ ε * |s| := by nlinarith only [hε, abs_nonneg s]

/-- **Genuine model-grounded cap competitor contradiction (`(1)` of Proof B)**:
if an affine support `(c₀, p)` touches `Mmin.v` at a boundary point `z ∈ unitBoundary` and `ε ∈ (0, 1)`
with an opposite-strip point `y₀ ∈ Q̄` (`(y₀ - z)⋅n ≤ -1`), then the sum of the 4 boundary
outward fluxes is **strictly positive** (`0 < fluxSum`). -/
theorem ch45_cap_competitor_strict_boundary_flux
    {a : ℝ} (Mmin : Ch45MinimizerAt a)
    {c₀ : ℝ} {p z n y₀ : ℝ × ℝ} {ε : ℝ}
    (hSupp : IsSupportingAffine Mmin.v c₀ p)
    (hz : z ∈ unitBoundary) (hzC : z ∈ affineContactSet Mmin.v c₀ p)
    (hy₀ : y₀ ∈ unitClosedSquare) (hy₀n : (y₀.1 - z.1) * n.1 + (y₀.2 - z.2) * n.2 ≤ -1)
    (hε0 : 0 < ε) (hε1 : ε < 1) (hn0 : n.1 ^ 2 + n.2 ^ 2 = 1) :
    let H := capPerturb c₀ p z n ε
    let g₁ := fun y : ℝ × ℝ => p.1 + 3 * max ((y.1 - z.1) * n.1 + (y.2 - z.2) * n.2 + ε) 0 * n.1
    let g₂ := fun y : ℝ × ℝ => p.2 + 3 * max ((y.1 - z.1) * n.1 + (y.2 - z.2) * n.2 + ε) 0 * n.2
    let v_max := fun y : ℝ × ℝ => max (Mmin.v y) (H y)
    0 < (∫ y₂ in (0 : ℝ)..1, (g₁ (1, y₂) - (a + 1)) * max (H (1, y₂) - Mmin.v (1, y₂)) 0) +
        (∫ y₂ in (0 : ℝ)..1, (a - g₁ (0, y₂)) * max (H (0, y₂) - Mmin.v (0, y₂)) 0) +
        (∫ y₁ in (0 : ℝ)..1, (g₂ (y₁, 1) - (a + 1)) * max (H (y₁, 1) - Mmin.v (y₁, 1)) 0) +
        (∫ y₁ in (0 : ℝ)..1, (a - g₂ (y₁, 0)) * max (H (y₁, 0) - Mmin.v (y₁, 0)) 0) := by
  intro H g₁ g₂ v_max
  have hP_le_v : ∀ y ∈ unitClosedSquare, c₀ + p.1 * y.1 + p.2 * y.2 ≤ Mmin.v y := fun y hy => by
    have h := hSupp y hy; linarith
  have hHz : Mmin.v z < H z := by
    have hzv : Mmin.v z = c₀ + p.1 * z.1 + p.2 * z.2 := hzC.2
    dsimp [H, capPerturb]
    rw [hzv, sub_self, sub_self, zero_mul, zero_mul, add_zero, zero_add, max_eq_left hε0.le]
    linarith [sq_pos_of_pos hε0]
  have hHy0 : H y₀ ≤ Mmin.v y₀ := by
    have hneg : (y₀.1 - z.1) * n.1 + (y₀.2 - z.2) * n.2 + ε ≤ 0 := by linarith
    dsimp [H, capPerturb]
    rw [max_eq_right hneg, sq, mul_zero, mul_zero, add_zero]
    exact hP_le_v y₀ hy₀
  have hHConv : ConvexOn ℝ unitClosedSquare H := by
    refine ⟨convex_Icc (0 : ℝ) 1 |>.prod (convex_Icc (0 : ℝ) 1), fun x _ y _ α β hα hβ hαβ => ?_⟩
    have hAff : c₀ + p.1 * (α * x.1 + β * y.1) + p.2 * (α * x.2 + β * y.2) =
        α * (c₀ + p.1 * x.1 + p.2 * x.2) + β * (c₀ + p.1 * y.1 + p.2 * y.2) := by
      calc c₀ + p.1 * (α * x.1 + β * y.1) + p.2 * (α * x.2 + β * y.2)
          = (α + β) * c₀ + p.1 * (α * x.1 + β * y.1) + p.2 * (α * x.2 + β * y.2) := by rw [hαβ]; ring
        _ = α * (c₀ + p.1 * x.1 + p.2 * x.2) + β * (c₀ + p.1 * y.1 + p.2 * y.2) := by ring
    let f₁ (u : ℝ × ℝ) := (u.1 - z.1) * n.1 + (u.2 - z.2) * n.2 + ε
    have hfComb : f₁ (α • x + β • y) = α * f₁ x + β * f₁ y := by
      dsimp [f₁]
      calc (α * x.1 + β * y.1 - z.1) * n.1 + (α * x.2 + β * y.2 - z.2) * n.2 + ε
          = (α * x.1 + β * y.1 - (α + β) * z.1) * n.1 + (α * x.2 + β * y.2 - (α + β) * z.2) * n.2 + (α + β) * ε := by
              rw [hαβ]; ring
        _ = α * f₁ x + β * f₁ y := by ring
    have hmaxConv : max (α * f₁ x + β * f₁ y) 0 ≤ α * max (f₁ x) 0 + β * max (f₁ y) 0 := by
      refine max_le ?_ (by positivity)
      exact add_le_add (mul_le_mul_of_nonneg_left (le_max_left _ _) hα) (mul_le_mul_of_nonneg_left (le_max_left _ _) hβ)
    have hsqConv : (max (f₁ (α • x + β • y)) 0) ^ 2 ≤ α * (max (f₁ x) 0) ^ 2 + β * (max (f₁ y) 0) ^ 2 := by
      rw [hfComb]
      have h1 := pow_le_pow_left₀ (le_max_right _ _) hmaxConv 2
      have h2 : (α * max (f₁ x) 0 + β * max (f₁ y) 0) ^ 2 ≤ α * (max (f₁ x) 0) ^ 2 + β * (max (f₁ y) 0) ^ 2 := by
        rw [show α * (max (f₁ x) 0) ^ 2 + β * (max (f₁ y) 0) ^ 2 =
            (α + β) * (α * (max (f₁ x) 0) ^ 2 + β * (max (f₁ y) 0) ^ 2) by rw [hαβ]; ring]
        nlinarith [mul_nonneg (mul_nonneg hα hβ) (sq_nonneg (max (f₁ x) 0 - max (f₁ y) 0))]
      exact h1.trans h2
    dsimp [H, capPerturb]
    change c₀ + p.1 * (α * x.1 + β * y.1) + p.2 * (α * x.2 + β * y.2) +
        (3 / 2) * (max (f₁ (α • x + β • y)) 0) ^ 2 ≤
      α * (c₀ + p.1 * x.1 + p.2 * x.2 + (3 / 2) * (max (f₁ x) 0) ^ 2) +
        β * (c₀ + p.1 * y.1 + p.2 * y.2 + (3 / 2) * (max (f₁ y) 0) ^ 2)
    linarith
  have hHCont : ContinuousOn H unitClosedSquare := by
    change ContinuousOn (fun y : ℝ × ℝ => c₀ + p.1 * y.1 + p.2 * y.2 +
        (3 / 2) * (max ((y.1 - z.1) * n.1 + (y.2 - z.2) * n.2 + ε) 0) ^ 2) unitClosedSquare
    fun_prop
  have hzBnd : ∀ y ∈ unitClosedSquare, |y.1 - z.1| ≤ 1 ∧ |y.2 - z.2| ≤ 1 := fun y hy =>
    ⟨abs_le.mpr ⟨by linarith [hy.1.1, hz.1.1.2], by linarith [hy.1.2, hz.1.1.1]⟩,
     abs_le.mpr ⟨by linarith [hy.2.1, hz.1.2.2], by linarith [hy.2.2, hz.1.2.1]⟩⟩
  have hn1 : |n.1| ≤ 1 := abs_le.mpr ⟨by nlinarith [sq_nonneg n.2], by nlinarith [sq_nonneg n.2]⟩
  have hn2 : |n.2| ≤ 1 := abs_le.mpr ⟨by nlinarith [sq_nonneg n.1], by nlinarith [sq_nonneg n.1]⟩
  have hHLip : IsLipschitzOnSquare H := by
    refine ⟨|p.1| + |p.2| + 3 * (2 + ε), by positivity, fun x hx y hy => ?_⟩
    let ux := (x.1 - z.1) * n.1 + (x.2 - z.2) * n.2 + ε
    let uy := (y.1 - z.1) * n.1 + (y.2 - z.2) * n.2 + ε
    have hux : max ux 0 ≤ 2 + ε := by
      have hu : |ux| ≤ |x.1 - z.1| * |n.1| + |x.2 - z.2| * |n.2| + ε := by
        calc |(x.1 - z.1) * n.1 + (x.2 - z.2) * n.2 + ε|
            ≤ |(x.1 - z.1) * n.1 + (x.2 - z.2) * n.2| + |ε| := abs_add_le _ _
          _ ≤ |(x.1 - z.1) * n.1| + |(x.2 - z.2) * n.2| + ε := by
              rw [abs_of_pos hε0]; linarith [abs_add_le ((x.1 - z.1) * n.1) ((x.2 - z.2) * n.2)]
          _ = |x.1 - z.1| * |n.1| + |x.2 - z.2| * |n.2| + ε := by rw [abs_mul, abs_mul]
      have h1 := (hzBnd x hx).1; have h2 := (hzBnd x hx).2
      have h1n : |x.1 - z.1| * |n.1| ≤ 1 * 1 := mul_le_mul h1 hn1 (abs_nonneg _) zero_le_one
      have h2n : |x.2 - z.2| * |n.2| ≤ 1 * 1 := mul_le_mul h2 hn2 (abs_nonneg _) zero_le_one
      exact max_le ((le_abs_self ux).trans (by linarith)) (by positivity)
    have huy : max uy 0 ≤ 2 + ε := by
      have hu : |uy| ≤ |y.1 - z.1| * |n.1| + |y.2 - z.2| * |n.2| + ε := by
        calc |(y.1 - z.1) * n.1 + (y.2 - z.2) * n.2 + ε|
            ≤ |(y.1 - z.1) * n.1 + (y.2 - z.2) * n.2| + |ε| := abs_add_le _ _
          _ ≤ |(y.1 - z.1) * n.1| + |(y.2 - z.2) * n.2| + ε := by
              rw [abs_of_pos hε0]; linarith [abs_add_le ((y.1 - z.1) * n.1) ((y.2 - z.2) * n.2)]
          _ = |y.1 - z.1| * |n.1| + |y.2 - z.2| * |n.2| + ε := by rw [abs_mul, abs_mul]
      have h1 := (hzBnd y hy).1; have h2 := (hzBnd y hy).2
      have h1n : |y.1 - z.1| * |n.1| ≤ 1 * 1 := mul_le_mul h1 hn1 (abs_nonneg _) zero_le_one
      have h2n : |y.2 - z.2| * |n.2| ≤ 1 * 1 := mul_le_mul h2 hn2 (abs_nonneg _) zero_le_one
      exact max_le ((le_abs_self uy).trans (by linarith)) (by positivity)
    have hMaxDiff : |max ux 0 - max uy 0| ≤ |x.1 - y.1| + |x.2 - y.2| := by
      have hu : ux - uy = (x.1 - y.1) * n.1 + (x.2 - y.2) * n.2 := by dsimp [ux, uy]; ring
      have hsub : |ux - uy| ≤ |x.1 - y.1| + |x.2 - y.2| := by
        rw [hu]
        calc |(x.1 - y.1) * n.1 + (x.2 - y.2) * n.2| ≤ |x.1 - y.1| * |n.1| + |x.2 - y.2| * |n.2| :=
              (abs_add_le _ _).trans_eq (by rw [abs_mul, abs_mul])
          _ ≤ |x.1 - y.1| * 1 + |x.2 - y.2| * 1 := add_le_add
              (mul_le_mul_of_nonneg_left hn1 (abs_nonneg _)) (mul_le_mul_of_nonneg_left hn2 (abs_nonneg _))
          _ = |x.1 - y.1| + |x.2 - y.2| := by ring
      have hm : |max ux 0 - max uy 0| ≤ |ux - uy| := by
        rcases le_total ux 0 with hx0 | hx0 <;> rcases le_total uy 0 with hy0 | hy0
        · simp [max_eq_right hx0, max_eq_right hy0]
        · rw [max_eq_right hx0, max_eq_left hy0, abs_le]; constructor <;>
            linarith [abs_nonneg (ux - uy), neg_le_abs (ux - uy), le_abs_self (ux - uy)]
        · rw [max_eq_left hx0, max_eq_right hy0, abs_le]; constructor <;>
            linarith [abs_nonneg (ux - uy), neg_le_abs (ux - uy), le_abs_self (ux - uy)]
        · rw [max_eq_left hx0, max_eq_left hy0]
      exact hm.trans hsub
    have hSqDiff : |(3 / 2 : ℝ) * (max ux 0) ^ 2 - (3 / 2) * (max uy 0) ^ 2| ≤
        3 * (2 + ε) * (|x.1 - y.1| + |x.2 - y.2|) := by
      have hid : (3 / 2 : ℝ) * (max ux 0) ^ 2 - (3 / 2) * (max uy 0) ^ 2 =
          (3 / 2) * (max ux 0 + max uy 0) * (max ux 0 - max uy 0) := by ring
      rw [hid, abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 3 / 2)]
      have hsum : |max ux 0 + max uy 0| ≤ 2 * (2 + ε) := by
        rw [abs_of_nonneg (add_nonneg (le_max_right _ _) (le_max_right _ _))]; linarith
      calc (3 / 2 : ℝ) * |max ux 0 + max uy 0| * |max ux 0 - max uy 0|
          ≤ (3 / 2) * (2 * (2 + ε)) * (|x.1 - y.1| + |x.2 - y.2|) :=
            mul_le_mul (mul_le_mul_of_nonneg_left hsum (by positivity)) hMaxDiff (abs_nonneg _) (by positivity)
        _ = 3 * (2 + ε) * (|x.1 - y.1| + |x.2 - y.2|) := by ring
    dsimp [H, capPerturb]
    calc |c₀ + p.1 * x.1 + p.2 * x.2 + (3 / 2) * (max ux 0) ^ 2 - (c₀ + p.1 * y.1 + p.2 * y.2 + (3 / 2) * (max uy 0) ^ 2)|
        = |p.1 * (x.1 - y.1) + p.2 * (x.2 - y.2) + ((3 / 2) * (max ux 0) ^ 2 - (3 / 2) * (max uy 0) ^ 2)| := by congr 1; ring
      _ ≤ |p.1 * (x.1 - y.1) + p.2 * (x.2 - y.2)| + |(3 / 2) * (max ux 0) ^ 2 - (3 / 2) * (max uy 0) ^ 2| := abs_add_le _ _
      _ ≤ (|p.1| * |x.1 - y.1| + |p.2| * |x.2 - y.2|) + 3 * (2 + ε) * (|x.1 - y.1| + |x.2 - y.2|) :=
          add_le_add ((abs_add_le _ _).trans_eq (by rw [abs_mul, abs_mul])) hSqDiff
      _ ≤ (|p.1| + |p.2| + 3 * (2 + ε)) * (|x.1 - y.1| + |x.2 - y.2|) := by
          nlinarith [abs_nonneg (x.1 - y.1), abs_nonneg (x.2 - y.2), abs_nonneg p.1, abs_nonneg p.2]
  have hVmaxConv : ConvexOn ℝ unitClosedSquare v_max := Mmin.hConv.sup hHConv
  have hVmaxCont : ContinuousOn v_max unitClosedSquare := Mmin.hCont.sup hHCont
  have hVmaxLip : IsLipschitzOnSquare v_max := by
    rcases Mmin.hLip with ⟨Lv, hLv0, hVLip⟩
    rcases hHLip with ⟨Lh, hLh0, hHLip'⟩
    refine ⟨max Lv Lh, le_max_of_le_left hLv0, fun x hx y hy => ?_⟩
    have h1 := hVLip x hx y hy; have h2 := hHLip' x hx y hy
    have hm : |max (Mmin.v x) (H x) - max (Mmin.v y) (H y)| ≤ max |Mmin.v x - Mmin.v y| |H x - H y| := by
      rcases le_total (Mmin.v x) (H x) with hx1 | hx1 <;> rcases le_total (Mmin.v y) (H y) with hy1 | hy1
      · rw [max_eq_right hx1, max_eq_right hy1]; exact le_max_right _ _
      · rw [max_eq_right hx1, max_eq_left hy1, abs_le]; constructor <;>
          linarith [neg_le_abs (Mmin.v x - Mmin.v y), neg_le_abs (H x - H y), le_abs_self (Mmin.v x - Mmin.v y),
            le_abs_self (H x - H y), le_max_left |Mmin.v x - Mmin.v y| |H x - H y|, le_max_right |Mmin.v x - Mmin.v y| |H x - H y|]
      · rw [max_eq_left hx1, max_eq_right hy1, abs_le]; constructor <;>
          linarith [neg_le_abs (Mmin.v x - Mmin.v y), neg_le_abs (H x - H y), le_abs_self (Mmin.v x - Mmin.v y),
            le_abs_self (H x - H y), le_max_left |Mmin.v x - Mmin.v y| |H x - H y|, le_max_right |Mmin.v x - Mmin.v y| |H x - H y|]
      · rw [max_eq_left hx1, max_eq_left hy1]; exact le_max_left _ _
    exact hm.trans (max_le (h1.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity)))
      (h2.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity))))
  have hVmaxNonneg : ∀ y ∈ unitClosedSquare, 0 ≤ v_max y := fun y hy => (Mmin.hNonneg y hy).trans (le_max_left _ _)
  have hg1Cont : ContinuousOn g₁ unitClosedSquare := by dsimp [g₁]; fun_prop
  have hg2Cont : ContinuousOn g₂ unitClosedSquare := by dsimp [g₂]; fun_prop
  have hDivCond : ∀ y ∈ unitOpenSquare, Mmin.v y < H y →
      HasFDerivAt H (g₁ y • ContinuousLinearMap.fst ℝ ℝ ℝ + g₂ y • ContinuousLinearMap.snd ℝ ℝ ℝ) y ∧
      ∃ d₁ d₂ : ℝ, HasDerivAt (fun t => g₁ (t, y.2)) d₁ y.1 ∧ HasDerivAt (fun t => g₂ (y.1, t)) d₂ y.2 ∧ d₁ + d₂ = 3 := by
    intro y hy hlt
    let u (w : ℝ × ℝ) := (w.1 - z.1) * n.1 + (w.2 - z.2) * n.2 + ε
    have huPos : 0 < u y := by
      by_contra! hle
      have hyC : y ∈ unitClosedSquare := ⟨⟨hy.1.1.le, hy.1.2.le⟩, ⟨hy.2.1.le, hy.2.2.le⟩⟩
      have hHle : H y ≤ Mmin.v y := by
        dsimp [H, capPerturb]; rw [max_eq_right hle]; linarith [hP_le_v y hyC]
      linarith
    have hLinU : HasFDerivAt u (n.1 • ContinuousLinearMap.fst ℝ ℝ ℝ + n.2 • ContinuousLinearMap.snd ℝ ℝ ℝ) y := by
      have h1 := (((ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt (x := y)).sub_const z.1).mul_const n.1
      have h2 := (((ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt (x := y)).sub_const z.2).mul_const n.2
      refine ((h1.add h2).add_const ε).congr_fderiv ?_
      apply ContinuousLinearMap.ext; intro w; simp [smul_eq_mul]
    have hHinge := (hinge_sq_hasDerivAt (u y)).comp_hasFDerivAt y hLinU
    have hAff : HasFDerivAt (fun w : ℝ × ℝ => c₀ + p.1 * w.1 + p.2 * w.2)
        (p.1 • ContinuousLinearMap.fst ℝ ℝ ℝ + p.2 • ContinuousLinearMap.snd ℝ ℝ ℝ) y := by
      have h1 := ((ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt (x := y)).const_mul p.1
      have h2 := ((ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt (x := y)).const_mul p.2
      refine (((hasFDerivAt_const c₀ y).add h1).add h2).congr_fderiv ?_
      apply ContinuousLinearMap.ext; intro w; simp [smul_eq_mul]
    refine ⟨(hAff.add hHinge).congr_fderiv (by apply ContinuousLinearMap.ext; intro w; dsimp [g₁, g₂, u]; simp [smul_eq_mul]; ring),
      3 * n.1 ^ 2, 3 * n.2 ^ 2, ?_, ?_, by linear_combination 3 * hn0⟩
    · have hu1 : HasDerivAt (fun t => p.1 + 3 * ((t - z.1) * n.1 + (y.2 - z.2) * n.2 + ε) * n.1) (3 * n.1 ^ 2) y.1 := by
        have ht := ((((hasDerivAt_id y.1).sub_const z.1).mul_const n.1).add_const ((y.2 - z.2) * n.2 + ε)).const_mul 3 |>.mul_const n.1
        have hEq1 : (0 : ℝ) + 3 * (1 * n.1) * n.1 = 3 * n.1 ^ 2 := by ring
        exact (((hasDerivAt_const y.1 p.1).add ht).congr_deriv hEq1).congr_of_eventuallyEq
          (Filter.Eventually.of_forall fun _ => by dsimp; ring)
      refine hu1.congr_of_eventuallyEq ?_
      have ho : IsOpen {t : ℝ | 0 < (t - z.1) * n.1 + (y.2 - z.2) * n.2 + ε} := isOpen_lt continuous_const (by fun_prop)
      filter_upwards [ho.mem_nhds huPos] with t ht
      dsimp [g₁]; rw [max_eq_left ht.le]
    · have hu2 : HasDerivAt (fun t => p.2 + 3 * ((y.1 - z.1) * n.1 + (t - z.2) * n.2 + ε) * n.2) (3 * n.2 ^ 2) y.2 := by
        have ht := ((((hasDerivAt_id y.2).sub_const z.2).mul_const n.2).const_add ((y.1 - z.1) * n.1 + ε)).const_mul 3 |>.mul_const n.2
        have hEq2 : (0 : ℝ) + 3 * (1 * n.2) * n.2 = 3 * n.2 ^ 2 := by ring
        exact (((hasDerivAt_const y.2 p.2).add ht).congr_deriv hEq2).congr_of_eventuallyEq
          (Filter.Eventually.of_forall fun _ => by dsimp; ring)
      refine hu2.congr_of_eventuallyEq ?_
      have ho : IsOpen {t : ℝ | 0 < (y.1 - z.1) * n.1 + (t - z.2) * n.2 + ε} := isOpen_lt continuous_const (by fun_prop)
      filter_upwards [ho.mem_nhds huPos] with t ht
      dsimp [g₂]; rw [max_eq_left ht.le]
  have hIBP := Mmin.hIBP_MaxPerturb H g₁ g₂ hHConv hHCont hHLip hg1Cont hg2Cont hDivCond
  have hMinJ := Mmin.hMinimizer v_max hVmaxConv hVmaxCont hVmaxLip hVmaxNonneg
  obtain ⟨hD0, hBreg, _⟩ := rcEnergyOn_bregman_identities (Mmin.hRCIntegrable v_max hVmaxConv hVmaxCont hVmaxLip)
  have hDpos : 0 < dirichletDiffOn unitOpenSquare Mmin.v v_max := by
    by_contra! hle
    have hdeq : dirichletDiffOn unitOpenSquare Mmin.v v_max = 0 := le_antisymm hle hD0
    obtain ⟨cConst, hcConst⟩ := Mmin.hZeroGradRigidity Mmin.v v_max Mmin.hLip hVmaxLip hdeq
    have hc1 := hcConst y₀ hy₀
    have hc2 := hcConst z hz.1
    have hv0 : v_max y₀ = Mmin.v y₀ := max_eq_left hHy0
    have hcz : 0 < cConst := by
      have hvz : v_max z = H z := max_eq_right hHz.le
      linarith
    linarith
  have hFV_pos : 0 < rcFirstVarOn unitOpenSquare a v_max v_max - rcFirstVarOn unitOpenSquare a v_max Mmin.v := by
    obtain ⟨_, _, hRev⟩ := rcEnergyOn_bregman_identities (Mmin.hRCIntegrable v_max hVmaxConv hVmaxCont hVmaxLip)
    change rochetChoneJ a Mmin.v ≤ rochetChoneJ a v_max at hMinJ
    unfold rochetChoneJ at hMinJ
    linarith
  have hEqFlux : (∫ y₂ in (0 : ℝ)..1, (g₁ (1, y₂) - (a + 1)) * max (H (1, y₂) - Mmin.v (1, y₂)) 0) +
      (∫ y₂ in (0 : ℝ)..1, (a - g₁ (0, y₂)) * max (H (0, y₂) - Mmin.v (0, y₂)) 0) +
      (∫ y₁ in (0 : ℝ)..1, (g₂ (y₁, 1) - (a + 1)) * max (H (y₁, 1) - Mmin.v (y₁, 1)) 0) +
      (∫ y₁ in (0 : ℝ)..1, (a - g₂ (y₁, 0)) * max (H (y₁, 0) - Mmin.v (y₁, 0)) 0) =
      rcFirstVarOn unitOpenSquare a v_max v_max - rcFirstVarOn unitOpenSquare a v_max Mmin.v := by
    simpa [v_max] using hIBP.symm
  linarith

/-- **Upper-Wall Contact Lemma (`Section 4` of Proof B)** valid for ALL `a ≥ 0` and the **closed**
tangential interval `[a, a + 1]` (corners included!): on the east wall `z₁ = 1`, `p₂ ∈ [a, a + 1]`
forces `a + 1 ≤ p₁`; symmetrically on the north wall `z₂ = 1`, `p₁ ∈ [a, a + 1]` forces `a + 1 ≤ p₂`. -/
theorem ch45_upper_wall_contact_lemma
    {a : ℝ} (Mmin : Ch45MinimizerAt a)
    {c₀ : ℝ} {p z : ℝ × ℝ}
    (hSupp : IsSupportingAffine Mmin.v c₀ p) (hzC : z ∈ affineContactSet Mmin.v c₀ p) :
    (z.1 = 1 → p.2 ∈ Set.Icc a (a + 1) → a + 1 ≤ p.1) ∧
    (z.2 = 1 → p.1 ∈ Set.Icc a (a + 1) → a + 1 ≤ p.2) := by
  refine ⟨?_, ?_⟩
  · intro hz1 hp2
    by_contra! hp1
    let ε := min (1 / 2 : ℝ) ((a + 1 - p.1) / 6)
    have hε0 : 0 < ε := lt_min (by norm_num) (by linarith)
    have hε1 : ε < 1 := (min_le_left _ _).trans_lt (by norm_num)
    have hp3ε : p.1 + 3 * ε < a + 1 := by
      have hm : ε ≤ (a + 1 - p.1) / 6 := min_le_right _ _
      linarith
    have hzB : z ∈ unitBoundary := ⟨hzC.1, fun hO => by linarith [hO.1.2]⟩
    have hy0 : (0, z.2) ∈ unitClosedSquare := ⟨⟨le_rfl, zero_le_one⟩, hzC.1.2⟩
    have hy0n : ((0 : ℝ) - z.1) * 1 + (z.2 - z.2) * 0 ≤ -1 := by rw [hz1]; norm_num
    have hFlux := ch45_cap_competitor_strict_boundary_flux Mmin hSupp hzB hzC hy0 hy0n hε0 hε1 (n := (1, 0)) (by norm_num)
    dsimp only at hFlux
    have hI1 : (∫ y₂ in (0 : ℝ)..1,
        (p.1 + 3 * max ((1 - z.1) * 1 + (y₂ - z.2) * 0 + ε) 0 * 1 - (a + 1)) *
          max (capPerturb c₀ p z (1, 0) ε (1, y₂) - Mmin.v (1, y₂)) 0) ≤ 0 := by
      have hn : 0 ≤ ∫ y₂ in (0 : ℝ)..1, -((p.1 + 3 * max ((1 - z.1) * 1 + (y₂ - z.2) * 0 + ε) 0 * 1 - (a + 1)) *
          max (capPerturb c₀ p z (1, 0) ε (1, y₂) - Mmin.v (1, y₂)) 0) := by
        refine intervalIntegral.integral_nonneg zero_le_one fun y₂ _ => neg_nonneg.mpr ?_
        have hfac1 : p.1 + 3 * max ((1 - z.1) * 1 + (y₂ - z.2) * 0 + ε) 0 * 1 - (a + 1) ≤ 0 := by
          rw [hz1]; simp [max_eq_left hε0.le]; linarith
        exact mul_nonpos_of_nonpos_of_nonneg hfac1 (le_max_right _ _)
      rw [intervalIntegral.integral_neg] at hn; exact neg_nonneg.mp hn
    have hI2 : (∫ y₂ in (0 : ℝ)..1,
        (a - (p.1 + 3 * max ((0 - z.1) * 1 + (y₂ - z.2) * 0 + ε) 0 * 1)) *
          max (capPerturb c₀ p z (1, 0) ε (0, y₂) - Mmin.v (0, y₂)) 0) = 0 := by
      have hz' : ∀ y₂ ∈ Set.uIcc (0 : ℝ) 1,
          (a - (p.1 + 3 * max ((0 - z.1) * 1 + (y₂ - z.2) * 0 + ε) 0 * 1)) *
            max (capPerturb c₀ p z (1, 0) ε (0, y₂) - Mmin.v (0, y₂)) 0 = 0 := fun y₂ hy₂ => by
        have hy0' : (0, y₂) ∈ unitClosedSquare := ⟨⟨le_rfl, zero_le_one⟩, Set.uIcc_of_le (zero_le_one : (0 : ℝ) ≤ 1) ▸ hy₂⟩
        have hneg : (0 - z.1) * 1 + (y₂ - z.2) * 0 + ε ≤ 0 := by rw [hz1]; linarith
        have hle : capPerturb c₀ p z (1, 0) ε (0, y₂) ≤ Mmin.v (0, y₂) := by
          unfold capPerturb; rw [max_eq_right hneg, sq, mul_zero, mul_zero, add_zero]; linarith [hSupp (0, y₂) hy0']
        rw [max_eq_right (sub_nonpos.mpr hle), mul_zero]
      rw [intervalIntegral.integral_congr hz', intervalIntegral.integral_zero]
    have hI3 : (∫ y₁ in (0 : ℝ)..1,
        (p.2 + 3 * max ((y₁ - z.1) * 1 + (1 - z.2) * 0 + ε) 0 * 0 - (a + 1)) *
          max (capPerturb c₀ p z (1, 0) ε (y₁, 1) - Mmin.v (y₁, 1)) 0) ≤ 0 := by
      have hn : 0 ≤ ∫ y₁ in (0 : ℝ)..1, -((p.2 + 3 * max ((y₁ - z.1) * 1 + (1 - z.2) * 0 + ε) 0 * 0 - (a + 1)) *
          max (capPerturb c₀ p z (1, 0) ε (y₁, 1) - Mmin.v (y₁, 1)) 0) :=
        intervalIntegral.integral_nonneg zero_le_one fun y₁ _ =>
          neg_nonneg.mpr (mul_nonpos_of_nonpos_of_nonneg (by simp [hp2.2]) (le_max_right _ _))
      rw [intervalIntegral.integral_neg] at hn; exact neg_nonneg.mp hn
    have hI4 : (∫ y₁ in (0 : ℝ)..1,
        (a - (p.2 + 3 * max ((y₁ - z.1) * 1 + (0 - z.2) * 0 + ε) 0 * 0)) *
          max (capPerturb c₀ p z (1, 0) ε (y₁, 0) - Mmin.v (y₁, 0)) 0) ≤ 0 := by
      have hn : 0 ≤ ∫ y₁ in (0 : ℝ)..1, -((a - (p.2 + 3 * max ((y₁ - z.1) * 1 + (0 - z.2) * 0 + ε) 0 * 0)) *
          max (capPerturb c₀ p z (1, 0) ε (y₁, 0) - Mmin.v (y₁, 0)) 0) :=
        intervalIntegral.integral_nonneg zero_le_one fun y₁ _ =>
          neg_nonneg.mpr (mul_nonpos_of_nonpos_of_nonneg (by simp [hp2.1]) (le_max_right _ _))
      rw [intervalIntegral.integral_neg] at hn; exact neg_nonneg.mp hn
    linarith
  · intro hz2 hp1
    by_contra! hp2
    let ε := min (1 / 2 : ℝ) ((a + 1 - p.2) / 6)
    have hε0 : 0 < ε := lt_min (by norm_num) (by linarith)
    have hε1 : ε < 1 := (min_le_left _ _).trans_lt (by norm_num)
    have hp3ε : p.2 + 3 * ε < a + 1 := by
      have hm : ε ≤ (a + 1 - p.2) / 6 := min_le_right _ _
      linarith
    have hzB : z ∈ unitBoundary := ⟨hzC.1, fun hO => by linarith [hO.2.2]⟩
    have hy0 : (z.1, 0) ∈ unitClosedSquare := ⟨hzC.1.1, ⟨le_rfl, zero_le_one⟩⟩
    have hy0n : (z.1 - z.1) * 0 + ((0 : ℝ) - z.2) * 1 ≤ -1 := by rw [hz2]; norm_num
    have hFlux := ch45_cap_competitor_strict_boundary_flux Mmin hSupp hzB hzC hy0 hy0n hε0 hε1 (n := (0, 1)) (by norm_num)
    dsimp only at hFlux
    have hI1 : (∫ y₂ in (0 : ℝ)..1,
        (p.1 + 3 * max ((1 - z.1) * 0 + (y₂ - z.2) * 1 + ε) 0 * 0 - (a + 1)) *
          max (capPerturb c₀ p z (0, 1) ε (1, y₂) - Mmin.v (1, y₂)) 0) ≤ 0 := by
      have hn : 0 ≤ ∫ y₂ in (0 : ℝ)..1, -((p.1 + 3 * max ((1 - z.1) * 0 + (y₂ - z.2) * 1 + ε) 0 * 0 - (a + 1)) *
          max (capPerturb c₀ p z (0, 1) ε (1, y₂) - Mmin.v (1, y₂)) 0) :=
        intervalIntegral.integral_nonneg zero_le_one fun y₂ _ =>
          neg_nonneg.mpr (mul_nonpos_of_nonpos_of_nonneg (by simp [hp1.2]) (le_max_right _ _))
      rw [intervalIntegral.integral_neg] at hn; exact neg_nonneg.mp hn
    have hI2 : (∫ y₂ in (0 : ℝ)..1,
        (a - (p.1 + 3 * max ((0 - z.1) * 0 + (y₂ - z.2) * 1 + ε) 0 * 0)) *
          max (capPerturb c₀ p z (0, 1) ε (0, y₂) - Mmin.v (0, y₂)) 0) ≤ 0 := by
      have hn : 0 ≤ ∫ y₂ in (0 : ℝ)..1, -((a - (p.1 + 3 * max ((0 - z.1) * 0 + (y₂ - z.2) * 1 + ε) 0 * 0)) *
          max (capPerturb c₀ p z (0, 1) ε (0, y₂) - Mmin.v (0, y₂)) 0) :=
        intervalIntegral.integral_nonneg zero_le_one fun y₂ _ =>
          neg_nonneg.mpr (mul_nonpos_of_nonpos_of_nonneg (by simp [hp1.1]) (le_max_right _ _))
      rw [intervalIntegral.integral_neg] at hn; exact neg_nonneg.mp hn
    have hI3 : (∫ y₁ in (0 : ℝ)..1,
        (p.2 + 3 * max ((y₁ - z.1) * 0 + (1 - z.2) * 1 + ε) 0 * 1 - (a + 1)) *
          max (capPerturb c₀ p z (0, 1) ε (y₁, 1) - Mmin.v (y₁, 1)) 0) ≤ 0 := by
      have hn : 0 ≤ ∫ y₁ in (0 : ℝ)..1, -((p.2 + 3 * max ((y₁ - z.1) * 0 + (1 - z.2) * 1 + ε) 0 * 1 - (a + 1)) *
          max (capPerturb c₀ p z (0, 1) ε (y₁, 1) - Mmin.v (y₁, 1)) 0) := by
        refine intervalIntegral.integral_nonneg zero_le_one fun y₁ _ => neg_nonneg.mpr ?_
        have hfac : p.2 + 3 * max ((y₁ - z.1) * 0 + (1 - z.2) * 1 + ε) 0 * 1 - (a + 1) ≤ 0 := by
          rw [hz2]; simp [max_eq_left hε0.le]; linarith
        exact mul_nonpos_of_nonpos_of_nonneg hfac (le_max_right _ _)
      rw [intervalIntegral.integral_neg] at hn; exact neg_nonneg.mp hn
    have hI4 : (∫ y₁ in (0 : ℝ)..1,
        (a - (p.2 + 3 * max ((y₁ - z.1) * 0 + (0 - z.2) * 1 + ε) 0 * 1)) *
          max (capPerturb c₀ p z (0, 1) ε (y₁, 0) - Mmin.v (y₁, 0)) 0) = 0 := by
      have hz' : ∀ y₁ ∈ Set.uIcc (0 : ℝ) 1,
          (a - (p.2 + 3 * max ((y₁ - z.1) * 0 + (0 - z.2) * 1 + ε) 0 * 1)) *
            max (capPerturb c₀ p z (0, 1) ε (y₁, 0) - Mmin.v (y₁, 0)) 0 = 0 := fun y₁ hy₁ => by
        have hy0' : (y₁, 0) ∈ unitClosedSquare := ⟨Set.uIcc_of_le (zero_le_one : (0 : ℝ) ≤ 1) ▸ hy₁, ⟨le_rfl, zero_le_one⟩⟩
        have hneg : (y₁ - z.1) * 0 + (0 - z.2) * 1 + ε ≤ 0 := by rw [hz2]; linarith
        have hle : capPerturb c₀ p z (0, 1) ε (y₁, 0) ≤ Mmin.v (y₁, 0) := by
          unfold capPerturb; rw [max_eq_right hneg, sq, mul_zero, mul_zero, add_zero]; linarith [hSupp (y₁, 0) hy0']
        rw [max_eq_right (sub_nonpos.mpr hle), mul_zero]
      rw [intervalIntegral.integral_congr hz', intervalIntegral.integral_zero]
    linarith

/-- **Open-Product Unique Interior Singleton (`Section 2` of Proof B)** valid for ALL `a ≥ 0`:
for any `p ∈ (a, a+1)²`, cap comparison excludes all 4 sides (`ch45_cap_competitor_strict_boundary_flux`),
so MRZ Theorem 1.1(1)–(2) produces a unique interior contact `y₀ ∈ (0, 1)²` with `0 < v(y₀)`. -/
theorem ch45_open_product_unique_interior_singleton
    {a : ℝ} (Mmin : Ch45MinimizerAt a)
    (hDiff : ∀ y ∈ unitOpenSquare, DifferentiableAt ℝ Mmin.v y)
    (hMRZ_subsingleton : ∀ (c₀ : ℝ) (p : ℝ × ℝ), p ∈ openProductSquare a →
      IsSupportingAffine Mmin.v c₀ p →
      (affineContactSet Mmin.v c₀ p ∩ unitBoundary = ∅) →
      (affineContactSet Mmin.v c₀ p).Subsingleton)
    {p : ℝ × ℝ} (hp : p ∈ openProductSquare a) :
    ∃ c₀ : ℝ, IsSupportingAffine Mmin.v c₀ p ∧
      ∃ y₀ ∈ unitOpenSquare,
        affineContactSet Mmin.v c₀ p = {y₀} ∧ 0 < Mmin.v y₀ := by
  have hMain := openProductSquare_boundary_flux_neg_and_interior_contact hp
  have hExcl : ∀ (c₀ : ℝ) (z n : ℝ × ℝ) (ε : ℝ),
      IsSupportingAffine Mmin.v c₀ p → z ∈ unitBoundary → z ∈ affineContactSet Mmin.v c₀ p →
      n.1 ^ 2 + n.2 ^ 2 = 1 → (∀ y ∈ unitClosedSquare, (y.1 - z.1) * n.1 + (y.2 - z.2) * n.2 ≤ 0) →
      0 < ε → ε < (min (min (p.1 - a) (a + 1 - p.1)) (min (p.2 - a) (a + 1 - p.2))) / 3 →
      let g := fun y : ℝ × ℝ =>
        (p.1 + 3 * max ((y.1 - z.1) * n.1 + (y.2 - z.2) * n.2 + ε) 0 * n.1,
         p.2 + 3 * max ((y.1 - z.1) * n.1 + (y.2 - z.2) * n.2 + ε) 0 * n.2)
      ((∀ y₂ ∈ Set.Icc (0 : ℝ) 1, (g (1, y₂)).1 - (a + 1) < 0) ∧
       (∀ y₂ ∈ Set.Icc (0 : ℝ) 1, -((g (0, y₂)).1 - a) < 0) ∧
       (∀ y₁ ∈ Set.Icc (0 : ℝ) 1, (g (y₁, 1)).2 - (a + 1) < 0) ∧
       (∀ y₁ ∈ Set.Icc (0 : ℝ) 1, -((g (y₁, 0)).2 - a) < 0)) → False := by
    intro c₀ z n ε hSupp hz hzC hn0 hNorm hε0 hεd g hgFlux
    have hε1 : ε < 1 := by
      have hd1 : min (min (p.1 - a) (a + 1 - p.1)) (min (p.2 - a) (a + 1 - p.2)) ≤ 1 := by
        have hpa : p.1 - a ≤ 1 := by linarith [hp.1.2]
        have h1 : min (p.1 - a) (a + 1 - p.1) ≤ p.1 - a := min_le_left _ _
        exact (min_le_left (min (p.1 - a) (a + 1 - p.1)) (min (p.2 - a) (a + 1 - p.2))).trans (h1.trans hpa)
      linarith
    have hStrip : ∃ y₀ ∈ unitClosedSquare, (y₀.1 - z.1) * n.1 + (y₀.2 - z.2) * n.2 ≤ -1 := by
      let y₀ : ℝ × ℝ := (if 0 ≤ n.1 then 0 else 1, if 0 ≤ n.2 then 0 else 1)
      let s₀ : ℝ × ℝ := (if 0 ≤ n.1 then 1 else 0, if 0 ≤ n.2 then 1 else 0)
      have hy0 : y₀ ∈ unitClosedSquare := by
        dsimp [y₀]; split_ifs <;> exact ⟨⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩⟩
      have hs0 : s₀ ∈ unitClosedSquare := by
        dsimp [s₀]; split_ifs <;> exact ⟨⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩⟩
      have hSnorm := hNorm s₀ hs0
      have hDiff1 : (y₀.1 - s₀.1) * n.1 = -|n.1| := by
        dsimp [y₀, s₀]; split_ifs with h1 <;> [rw [abs_of_nonneg h1]; rw [abs_of_neg (not_le.mp h1)]] <;> ring
      have hDiff2 : (y₀.2 - s₀.2) * n.2 = -|n.2| := by
        dsimp [y₀, s₀]; split_ifs with h2 <;> [rw [abs_of_nonneg h2]; rw [abs_of_neg (not_le.mp h2)]] <;> ring
      have hAbsSumSq : 1 ≤ (|n.1| + |n.2|) ^ 2 := by
        have hm := mul_nonneg (abs_nonneg n.1) (abs_nonneg n.2)
        have h1 : n.1 ^ 2 + n.2 ^ 2 = 1 := hn0
        have hsq1 : |n.1| ^ 2 = n.1 ^ 2 := sq_abs _
        have hsq2 : |n.2| ^ 2 = n.2 ^ 2 := sq_abs _
        nlinarith
      have hAbsSum : 1 ≤ |n.1| + |n.2| := by nlinarith [abs_nonneg n.1, abs_nonneg n.2]
      refine ⟨y₀, hy0, ?_⟩
      linarith [hSnorm, hDiff1, hDiff2, hAbsSum]
    obtain ⟨y₀, hy₀, hy₀n⟩ := hStrip
    have hFlux := ch45_cap_competitor_strict_boundary_flux Mmin hSupp hz hzC hy₀ hy₀n hε0 hε1 hn0
    dsimp only at hFlux
    have h1 : (∫ y₂ in (0 : ℝ)..1,
        ((p.1 + 3 * max ((1 - z.1) * n.1 + (y₂ - z.2) * n.2 + ε) 0 * n.1) - (a + 1)) *
          max (capPerturb c₀ p z n ε (1, y₂) - Mmin.v (1, y₂)) 0) ≤ 0 := by
      have hn : 0 ≤ ∫ y₂ in (0 : ℝ)..1, -(((p.1 + 3 * max ((1 - z.1) * n.1 + (y₂ - z.2) * n.2 + ε) 0 * n.1) - (a + 1)) *
          max (capPerturb c₀ p z n ε (1, y₂) - Mmin.v (1, y₂)) 0) :=
        intervalIntegral.integral_nonneg zero_le_one fun y₂ hy₂ =>
          neg_nonneg.mpr (mul_nonpos_of_nonpos_of_nonneg (hgFlux.1 y₂ (Set.uIcc_of_le (zero_le_one : (0 : ℝ) ≤ 1) ▸ hy₂)).le (le_max_right _ _))
      rw [intervalIntegral.integral_neg] at hn; exact neg_nonneg.mp hn
    have h2 : (∫ y₂ in (0 : ℝ)..1,
        (a - (p.1 + 3 * max ((0 - z.1) * n.1 + (y₂ - z.2) * n.2 + ε) 0 * n.1)) *
          max (capPerturb c₀ p z n ε (0, y₂) - Mmin.v (0, y₂)) 0) ≤ 0 := by
      have hn : 0 ≤ ∫ y₂ in (0 : ℝ)..1, -((a - (p.1 + 3 * max ((0 - z.1) * n.1 + (y₂ - z.2) * n.2 + ε) 0 * n.1)) *
          max (capPerturb c₀ p z n ε (0, y₂) - Mmin.v (0, y₂)) 0) :=
        intervalIntegral.integral_nonneg zero_le_one fun y₂ hy₂ =>
          neg_nonneg.mpr (mul_nonpos_of_nonpos_of_nonneg (by linarith [hgFlux.2.1 y₂ (Set.uIcc_of_le (zero_le_one : (0 : ℝ) ≤ 1) ▸ hy₂)])
            (le_max_right _ _))
      rw [intervalIntegral.integral_neg] at hn; exact neg_nonneg.mp hn
    have h3 : (∫ y₁ in (0 : ℝ)..1,
        ((p.2 + 3 * max ((y₁ - z.1) * n.1 + (1 - z.2) * n.2 + ε) 0 * n.2) - (a + 1)) *
          max (capPerturb c₀ p z n ε (y₁, 1) - Mmin.v (y₁, 1)) 0) ≤ 0 := by
      have hn : 0 ≤ ∫ y₁ in (0 : ℝ)..1, -(((p.2 + 3 * max ((y₁ - z.1) * n.1 + (1 - z.2) * n.2 + ε) 0 * n.2) - (a + 1)) *
          max (capPerturb c₀ p z n ε (y₁, 1) - Mmin.v (y₁, 1)) 0) :=
        intervalIntegral.integral_nonneg zero_le_one fun y₁ hy₁ =>
          neg_nonneg.mpr (mul_nonpos_of_nonpos_of_nonneg (hgFlux.2.2.1 y₁ (Set.uIcc_of_le (zero_le_one : (0 : ℝ) ≤ 1) ▸ hy₁)).le (le_max_right _ _))
      rw [intervalIntegral.integral_neg] at hn; exact neg_nonneg.mp hn
    have h4 : (∫ y₁ in (0 : ℝ)..1,
        (a - (p.2 + 3 * max ((y₁ - z.1) * n.1 + (0 - z.2) * n.2 + ε) 0 * n.2)) *
          max (capPerturb c₀ p z n ε (y₁, 0) - Mmin.v (y₁, 0)) 0) ≤ 0 := by
      have hn : 0 ≤ ∫ y₁ in (0 : ℝ)..1, -((a - (p.2 + 3 * max ((y₁ - z.1) * n.1 + (0 - z.2) * n.2 + ε) 0 * n.2)) *
          max (capPerturb c₀ p z n ε (y₁, 0) - Mmin.v (y₁, 0)) 0) :=
        intervalIntegral.integral_nonneg zero_le_one fun y₁ hy₁ =>
          neg_nonneg.mpr (mul_nonpos_of_nonpos_of_nonneg (by linarith [hgFlux.2.2.2 y₁ (Set.uIcc_of_le (zero_le_one : (0 : ℝ) ≤ 1) ▸ hy₁)])
            (le_max_right _ _))
      rw [intervalIntegral.integral_neg] at hn; exact neg_nonneg.mp hn
    linarith
  obtain ⟨c₀, hSupp, y₀, hy₀, hEq⟩ :=
    hMain.2.2.2 Mmin.ha Mmin.hCont hExcl (fun c₀ => hMRZ_subsingleton c₀ p hp)
  have hy₀_mem : y₀ ∈ affineContactSet Mmin.v c₀ p := by rw [hEq]; exact Set.mem_singleton y₀
  have hvPos : 0 < Mmin.v y₀ := by
    by_contra! hv0
    have hveq0 : Mmin.v y₀ = 0 := le_antisymm hv0 (Mmin.hNonneg y₀
      ⟨⟨hy₀.1.1.le, hy₀.1.2.le⟩, ⟨hy₀.2.1.le, hy₀.2.2.le⟩⟩)
    have hO : IsOpen unitOpenSquare := isOpen_Ioo.prod isOpen_Ioo
    have hLocMin : IsLocalMin Mmin.v y₀ := by
      refine Filter.Eventually.mono (hO.mem_nhds hy₀) fun y hy => ?_
      have hge := Mmin.hNonneg y ⟨⟨hy.1.1.le, hy.1.2.le⟩, ⟨hy.2.1.le, hy.2.2.le⟩⟩
      linarith
    have hf0 : fderiv ℝ Mmin.v y₀ = 0 := hLocMin.fderiv_eq_zero
    have hLMin : IsLocalMin (fun y => Mmin.v y - (c₀ + p.1 * y.1 + p.2 * y.2)) y₀ := by
      refine Filter.Eventually.mono (hO.mem_nhds hy₀) fun y hy => ?_
      have h1 := hSupp y ⟨⟨hy.1.1.le, hy.1.2.le⟩, ⟨hy.2.1.le, hy.2.2.le⟩⟩
      have h2 := hy₀_mem.2
      linarith
    have hDlin : HasFDerivAt (fun y : ℝ × ℝ => c₀ + p.1 * y.1 + p.2 * y.2)
        (p.1 • ContinuousLinearMap.fst ℝ ℝ ℝ + p.2 • ContinuousLinearMap.snd ℝ ℝ ℝ) y₀ := by
      have h1 := ((ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt (x := y₀)).const_mul p.1
      have h2 := ((ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt (x := y₀)).const_mul p.2
      exact (((hasFDerivAt_const c₀ y₀).add h1).add h2).congr_fderiv
        (by apply ContinuousLinearMap.ext; intro z; simp [smul_eq_mul])
    have hDsub : HasFDerivAt (fun y => Mmin.v y - (c₀ + p.1 * y.1 + p.2 * y.2))
        (fderiv ℝ Mmin.v y₀ - (p.1 • ContinuousLinearMap.fst ℝ ℝ ℝ + p.2 • ContinuousLinearMap.snd ℝ ℝ ℝ)) y₀ :=
      (hDiff y₀ hy₀).hasFDerivAt.sub hDlin
    have hZeroF : fderiv ℝ Mmin.v y₀ - (p.1 • ContinuousLinearMap.fst ℝ ℝ ℝ + p.2 • ContinuousLinearMap.snd ℝ ℝ ℝ) = 0 := by
      rw [← hDsub.fderiv]; exact hLMin.fderiv_eq_zero
    rw [hf0, zero_sub, neg_eq_zero] at hZeroF
    have hpe : (p.1 • ContinuousLinearMap.fst ℝ ℝ ℝ + p.2 • ContinuousLinearMap.snd ℝ ℝ ℝ) (1, 0) = 0 := by
      rw [hZeroF]; rfl
    simp only [add_apply, smul_apply, ContinuousLinearMap.coe_fst',
      ContinuousLinearMap.coe_snd', smul_eq_mul, mul_one, mul_zero, add_zero] at hpe
    linarith [Mmin.ha, hp.1.1]
  exact ⟨c₀, hSupp, y₀, hy₀, hEq, hvPos⟩

/-- Helper: interior differentiability of convex `f` implies subgradient at `x ∈ (0, 1)²` on `[0, 1]²`. -/
private lemma convex_hasFDerivAt_isSubgrad2D {f : ℝ × ℝ → ℝ}
    (hConv : ConvexOn ℝ unitClosedSquare f)
    (hDiff : ∀ y ∈ unitOpenSquare, DifferentiableAt ℝ f y)
    {x : ℝ × ℝ} (hx : x ∈ unitOpenSquare) :
    F06FormalEconLab.Ch4_4.IsSubgrad2D unitClosedSquare f x (grad2D f x) := by
  refine ⟨⟨⟨hx.1.1.le, hx.1.2.le⟩, ⟨hx.2.1.le, hx.2.2.le⟩⟩, fun z hz => ?_⟩
  let γ (t : ℝ) : ℝ × ℝ := (1 - t) • x + t • z
  have hγ0 : γ 0 = x := by ext <;> simp [γ]
  have hDerivγ : HasDerivAt γ (z - x) 0 := by
    have h1 : HasDerivAt (fun t : ℝ => (1 - t) • x) ((-1 : ℝ) • x) 0 :=
      ((((hasDerivAt_const (0 : ℝ) (1 : ℝ)).sub (hasDerivAt_id 0)).smul_const x).congr_of_eventuallyEq
        (Filter.Eventually.of_forall fun _ => rfl)).congr_deriv (by simp)
    have h2 : HasDerivAt (fun t : ℝ => t • z) ((1 : ℝ) • z) 0 :=
      (hasDerivAt_id (0 : ℝ)).smul_const z
    refine (h1.add h2).congr_deriv ?_
    ext <;> simp <;> ring
  have hGrad : HasFDerivAt f ((grad2D f x).1 • ContinuousLinearMap.fst ℝ ℝ ℝ +
      (grad2D f x).2 • ContinuousLinearMap.snd ℝ ℝ ℝ) x := by
    have hF := (hDiff x hx).hasFDerivAt
    refine hF.congr_fderiv ?_
    apply ContinuousLinearMap.ext; intro w
    have hw : w = w.1 • ((1 : ℝ), (0 : ℝ)) + w.2 • ((0 : ℝ), (1 : ℝ)) := by ext <;> simp
    conv_lhs => rw [hw]
    rw [map_add, map_smul, map_smul]
    simp [grad2D, smul_eq_mul]
    ring
  have hComp : HasDerivAt (fun t : ℝ => f (γ t))
      ((grad2D f x).1 * (z.1 - x.1) + (grad2D f x).2 * (z.2 - x.2)) 0 := by
    have hGrad0 : HasFDerivAt f ((grad2D f x).1 • ContinuousLinearMap.fst ℝ ℝ ℝ +
        (grad2D f x).2 • ContinuousLinearMap.snd ℝ ℝ ℝ) (γ 0) := hγ0.symm ▸ hGrad
    have hc := hGrad0.comp_hasDerivAt (0 : ℝ) hDerivγ
    refine hc.congr_deriv ?_
    simp [smul_eq_mul]
  have hSlopeLe : ∀ t ∈ Set.Ioo (0 : ℝ) 1,
      (f (γ t) - f x) / t ≤ f z - f x := fun t ht => by
    have hxC : x ∈ unitClosedSquare := ⟨⟨hx.1.1.le, hx.1.2.le⟩, ⟨hx.2.1.le, hx.2.2.le⟩⟩
    have hcv : f ((1 - t) • x + t • z) ≤ (1 - t) * f x + t * f z :=
      hConv.2 hxC hz (sub_nonneg.mpr ht.2.le) ht.1.le (by ring)
    change f (γ t) ≤ (1 - t) * f x + t * f z at hcv
    exact (div_le_iff₀ ht.1).2 (by linarith)
  have hTend := hComp.tendsto_slope_zero.mono_left
    (nhdsWithin_mono (0 : ℝ) (fun _ ht => ne_of_gt ht : Set.Ioi (0 : ℝ) ⊆ {(0 : ℝ)}ᶜ))
  have hEv : ∀ᶠ t in nhdsWithin (0 : ℝ) (Set.Ioi 0), t⁻¹ • (f (γ (0 + t)) - f (γ 0)) ≤ f z - f x := by
    filter_upwards [Ioo_mem_nhdsGT (zero_lt_one : (0 : ℝ) < 1)] with t ht
    rw [zero_add, smul_eq_mul, inv_mul_eq_div, hγ0]
    exact hSlopeLe t ht
  have hLim := le_of_tendsto hTend hEv
  linarith

/-- **Section 2 Diagonal Corner Limit & Positive Initial Radius (`a ≥ 0`)**:
diagonal allocation symmetry + one-dimensional convexity give `q(t) → a + 1`, forward-difference
bound on `U(x) = v(1 - x) + (a+1)(x₁+x₂)` (`Ch4.ne_vertex_uniform_gradient_limit`) proves
`grad2D v y → (a+1, a+1)` uniformly near `(1, 1)`, yielding `0 < r₀ ≤ 1` with `D_{r₀} ⊆ G`, hence
`0 < neMaxRadius v a ≤ 1` and `neQuarterDisk (neMaxRadius v a) ⊆ highProductRegion v a`. -/
theorem ch45_diagonal_limit_and_initial_positive_radius
    {a : ℝ} (Mmin : Ch45MinimizerAt a)
    (hDiff : ∀ y ∈ unitOpenSquare, DifferentiableAt ℝ Mmin.v y)
    (hMRZ_subsingleton : ∀ (c₀ : ℝ) (p : ℝ × ℝ), p ∈ openProductSquare a →
      IsSupportingAffine Mmin.v c₀ p →
      (affineContactSet Mmin.v c₀ p ∩ unitBoundary = ∅) →
      (affineContactSet Mmin.v c₀ p).Subsingleton) :
    (∀ b : ℝ, a < b → b < a + 1 → ∃ t ∈ Set.Ioo (0 : ℝ) 1,
      grad2D Mmin.v (t, t) = (b, b)) ∧
    Filter.Tendsto (fun t : ℝ => (grad2D Mmin.v (t, t)).1) (nhdsWithin 1 (Set.Iio 1)) (nhds (a + 1)) ∧
    (∃ r₀ ∈ Set.Ioc (0 : ℝ) 1, neQuarterDisk r₀ ⊆ highProductRegion Mmin.v a) ∧
    0 < neMaxRadius Mmin.v a ∧ neMaxRadius Mmin.v a ≤ 1 ∧
    neQuarterDisk (neMaxRadius Mmin.v a) ⊆ highProductRegion Mmin.v a := by
  have hDiagCov : ∀ b : ℝ, a < b → b < a + 1 → ∃ t ∈ Set.Ioo (0 : ℝ) 1, grad2D Mmin.v (t, t) = (b, b) := by
    intro b hb1 hb2
    obtain ⟨c₀, hSupp, y₀, hy₀, hEq, _⟩ :=
      ch45_open_product_unique_interior_singleton Mmin hDiff hMRZ_subsingleton (p := (b, b))
        ⟨⟨hb1, hb2⟩, ⟨hb1, hb2⟩⟩
    have hy₀Mem : y₀ ∈ affineContactSet Mmin.v c₀ (b, b) := by rw [hEq]; exact Set.mem_singleton y₀
    have hySwap : (y₀.2, y₀.1) ∈ affineContactSet Mmin.v c₀ (b, b) := by
      refine ⟨⟨hy₀Mem.1.2, hy₀Mem.1.1⟩, ?_⟩
      rw [Mmin.hSymm y₀ hy₀Mem.1, hy₀Mem.2]; ring
    have hyEq : (y₀.2, y₀.1) = y₀ := by rw [hEq] at hySwap; exact Set.mem_singleton_iff.mp hySwap
    have hy21 : y₀.2 = y₀.1 := congrArg Prod.fst hyEq
    have hy₀' : (y₀.1, y₀.1) = y₀ := by ext <;> [rfl; exact hy21.symm]
    refine ⟨y₀.1, hy₀.1, ?_⟩
    rw [hy₀']
    have hO : IsOpen unitOpenSquare := isOpen_Ioo.prod isOpen_Ioo
    have hLMin : IsLocalMin (fun y => Mmin.v y - (c₀ + b * y.1 + b * y.2)) y₀ := by
      refine Filter.Eventually.mono (hO.mem_nhds hy₀) fun y hy => ?_
      have h1 := hSupp y ⟨⟨hy.1.1.le, hy.1.2.le⟩, ⟨hy.2.1.le, hy.2.2.le⟩⟩
      have h2 := hy₀Mem.2
      linarith
    have hDlin : HasFDerivAt (fun y : ℝ × ℝ => c₀ + b * y.1 + b * y.2)
        (b • ContinuousLinearMap.fst ℝ ℝ ℝ + b • ContinuousLinearMap.snd ℝ ℝ ℝ) y₀ := by
      have h1 := ((ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt (x := y₀)).const_mul b
      have h2 := ((ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt (x := y₀)).const_mul b
      exact (((hasFDerivAt_const c₀ y₀).add h1).add h2).congr_fderiv
        (by apply ContinuousLinearMap.ext; intro z; simp [smul_eq_mul])
    have hZeroF := ((hDiff y₀ hy₀).hasFDerivAt.sub hDlin).fderiv ▸ hLMin.fderiv_eq_zero
    have hF : fderiv ℝ Mmin.v y₀ = b • ContinuousLinearMap.fst ℝ ℝ ℝ + b • ContinuousLinearMap.snd ℝ ℝ ℝ :=
      sub_eq_zero.mp hZeroF
    unfold grad2D
    ext <;> simp [hF, smul_eq_mul]
  let q (t : ℝ) : ℝ := (grad2D Mmin.v (t, t)).1
  have hqSymm : ∀ t ∈ Set.Ioo (0 : ℝ) 1, (grad2D Mmin.v (t, t)).2 = q t := fun t ht => by
    have hp1 : HasDerivAt (fun s : ℝ => (t, s)) (0, 1) t :=
      ((hasDerivAt_const t t).prodMk (hasDerivAt_id t)).congr_of_eventuallyEq
        (Filter.Eventually.of_forall fun _ => rfl)
    have hp2 : HasDerivAt (fun s : ℝ => (s, t)) (1, 0) t :=
      ((hasDerivAt_id t).prodMk (hasDerivAt_const t t)).congr_of_eventuallyEq
        (Filter.Eventually.of_forall fun _ => rfl)
    have hF1' : HasFDerivAt Mmin.v (fderiv ℝ Mmin.v (t, t)) ((fun s : ℝ => (t, s)) t) :=
      (hDiff (t, t) ⟨ht, ht⟩).hasFDerivAt
    have hF2' : HasFDerivAt Mmin.v (fderiv ℝ Mmin.v (t, t)) ((fun s : ℝ => (s, t)) t) :=
      (hDiff (t, t) ⟨ht, ht⟩).hasFDerivAt
    have hF1 : HasDerivAt (fun s : ℝ => Mmin.v (t, s)) (grad2D Mmin.v (t, t)).2 t :=
      ((HasFDerivAt.comp (f := fun s : ℝ => (t, s)) t hF1' hp1.hasFDerivAt).hasDerivAt).congr_deriv
        (by simp [grad2D])
    have hF2 : HasDerivAt (fun s : ℝ => Mmin.v (s, t)) (grad2D Mmin.v (t, t)).1 t :=
      ((HasFDerivAt.comp (f := fun s : ℝ => (s, t)) t hF2' hp2.hasFDerivAt).hasDerivAt).congr_deriv
        (by simp [grad2D])
    have hEqFn : Set.EqOn (fun s : ℝ => Mmin.v (t, s)) (fun s : ℝ => Mmin.v (s, t)) (Set.Ioo 0 1) :=
      fun s hs => Mmin.hSymm (s, t) ⟨⟨hs.1.le, hs.2.le⟩, ⟨ht.1.le, ht.2.le⟩⟩
    have hEqEv : (fun s : ℝ => Mmin.v (t, s)) =ᶠ[nhds t] (fun s : ℝ => Mmin.v (s, t)) :=
      Filter.eventuallyEq_of_mem (isOpen_Ioo.mem_nhds ht) hEqFn
    exact hF1.unique (hF2.congr_of_eventuallyEq hEqEv)
  have hSubGradV : ∀ y ∈ unitOpenSquare, F06FormalEconLab.Ch4_4.IsSubgrad2D unitClosedSquare Mmin.v y (grad2D Mmin.v y) :=
    fun y hy => convex_hasFDerivAt_isSubgrad2D Mmin.hConv hDiff hy
  have hqMono : ∀ t₁ ∈ Set.Ioo (0 : ℝ) 1, ∀ t₂ ∈ Set.Ioo (0 : ℝ) 1, t₁ ≤ t₂ → q t₁ ≤ q t₂ := by
    intro t₁ ht₁ t₂ ht₂ hle
    rcases eq_or_lt_of_le hle with rfl | hlt
    · exact le_rfl
    · have h1 := (hSubGradV (t₁, t₁) ⟨ht₁, ht₁⟩).2 (t₂, t₂) ⟨⟨ht₂.1.le, ht₂.2.le⟩, ⟨ht₂.1.le, ht₂.2.le⟩⟩
      have h2 := (hSubGradV (t₂, t₂) ⟨ht₂, ht₂⟩).2 (t₁, t₁) ⟨⟨ht₁.1.le, ht₁.2.le⟩, ⟨ht₁.1.le, ht₁.2.le⟩⟩
      rw [hqSymm t₁ ht₁] at h1
      rw [hqSymm t₂ ht₂] at h2
      have hsum : (q t₂ - q t₁) * (2 * (t₂ - t₁)) ≥ 0 := by linarith
      have hpos : 0 < 2 * (t₂ - t₁) := by linarith
      linarith [nonneg_of_mul_nonneg_left hsum hpos]
  have hqUp : ∀ t ∈ Set.Ioo (0 : ℝ) 1, q t ≤ a + 1 := fun t ht => by
    let δ := (1 - t) / 2
    have hδ : 0 < δ := half_pos (sub_pos.mpr ht.2)
    have ht1 : (t + δ, t) ∈ unitClosedSquare := by
      change (0 ≤ t + δ ∧ t + δ ≤ 1) ∧ (0 ≤ t ∧ t ≤ 1)
      dsimp [δ]
      exact ⟨⟨by linarith [ht.1], by linarith [ht.2]⟩, ⟨ht.1.le, ht.2.le⟩⟩
    have hSub := (hSubGradV (t, t) ⟨ht, ht⟩).2 (t + δ, t) ht1
    have hUp := Mmin.hUpperSlope (t, t) (t + δ, t)
      ⟨⟨ht.1.le, ht.2.le⟩, ⟨ht.1.le, ht.2.le⟩⟩ ht1 (by linarith) le_rfl
    have hmul : q t * δ ≤ (a + 1) * δ := by linarith
    exact le_of_mul_le_mul_right hmul hδ
  have hqTend : Filter.Tendsto q (nhdsWithin 1 (Set.Iio 1)) (nhds (a + 1)) := by
    rw [Metric.tendsto_nhdsWithin_nhds]
    intro ε hε
    let b := max (a + 1 / 2) (a + 1 - ε / 2)
    have hba : a < b := by linarith [le_max_left (a + 1 / 2) (a + 1 - ε / 2)]
    have hba1 : b < a + 1 := max_lt (by linarith) (by linarith)
    obtain ⟨t₀, ht₀, hqt₀⟩ := hDiagCov b hba hba1
    have hqt₀_eq : q t₀ = b := by dsimp [q]; rw [hqt₀]
    refine ⟨1 - t₀, sub_pos.mpr ht₀.2, fun t ht hdt => ?_⟩
    rw [Real.dist_eq, abs_lt] at hdt
    have htIoo : t ∈ Set.Ioo (0 : ℝ) 1 := ⟨by linarith [ht₀.1], ht⟩
    have ht0_le : t₀ ≤ t := by linarith
    have h1 := hqMono t₀ ht₀ t htIoo ht0_le
    have h2 := hqUp t htIoo
    rw [Real.dist_eq, abs_lt]
    have hb2 : a + 1 - ε / 2 ≤ b := le_max_right _ _
    constructor <;> linarith
  -- Construct inward auxiliary function U(x) = v(1-x) - v(1,1) + (a+1)(x₁+x₂)
  let U (x : ℝ × ℝ) : ℝ := Mmin.v (1 - x.1, 1 - x.2) - Mmin.v (1, 1) + (a + 1) * (x.1 + x.2)
  have hUZero : U (0, 0) = 0 := by dsimp [U]; norm_num
  have hUMono : ∀ x ∈ unitClosedSquare, ∀ y ∈ unitClosedSquare, x.1 ≤ y.1 → x.2 ≤ y.2 → U x ≤ U y := by
    intro x hx y hy h1 h2
    have hx' : (1 - x.1, 1 - x.2) ∈ unitClosedSquare :=
      ⟨⟨by linarith [hx.1.2], by linarith [hx.1.1]⟩, ⟨by linarith [hx.2.2], by linarith [hx.2.1]⟩⟩
    have hy' : (1 - y.1, 1 - y.2) ∈ unitClosedSquare :=
      ⟨⟨by linarith [hy.1.2], by linarith [hy.1.1]⟩, ⟨by linarith [hy.2.2], by linarith [hy.2.1]⟩⟩
    have hUp := Mmin.hUpperSlope (1 - y.1, 1 - y.2) (1 - x.1, 1 - x.2) hy' hx' (by linarith) (by linarith)
    dsimp [U]; linarith
  have hUConv : ConvexOn ℝ unitClosedSquare U := by
    refine ⟨convex_Icc (0 : ℝ) 1 |>.prod (convex_Icc (0 : ℝ) 1), fun x hx y hy α β hα hβ hαβ => ?_⟩
    have hx' : (1 - x.1, 1 - x.2) ∈ unitClosedSquare :=
      ⟨⟨by linarith [hx.1.2], by linarith [hx.1.1]⟩, ⟨by linarith [hx.2.2], by linarith [hx.2.1]⟩⟩
    have hy' : (1 - y.1, 1 - y.2) ∈ unitClosedSquare :=
      ⟨⟨by linarith [hy.1.2], by linarith [hy.1.1]⟩, ⟨by linarith [hy.2.2], by linarith [hy.2.1]⟩⟩
    have hpt : (1 - (α * x.1 + β * y.1), 1 - (α * x.2 + β * y.2)) =
        α • (1 - x.1, 1 - x.2) + β • (1 - y.1, 1 - y.2) := by
      ext
      · calc 1 - (α * x.1 + β * y.1) = (α + β) - (α * x.1 + β * y.1) := by rw [hαβ]
          _ = α * (1 - x.1) + β * (1 - y.1) := by ring
      · calc 1 - (α * x.2 + β * y.2) = (α + β) - (α * x.2 + β * y.2) := by rw [hαβ]
          _ = α * (1 - x.2) + β * (1 - y.2) := by ring
    have hv := Mmin.hConv.2 hx' hy' hα hβ hαβ
    dsimp [U]
    change Mmin.v (1 - (α * x.1 + β * y.1), 1 - (α * x.2 + β * y.2)) - Mmin.v (1, 1) +
        (a + 1) * ((α * x.1 + β * y.1) + (α * x.2 + β * y.2)) ≤ _
    rw [hpt]
    have hlin : (a + 1) * ((α * x.1 + β * y.1) + (α * x.2 + β * y.2)) =
        α * ((a + 1) * (x.1 + x.2)) + β * ((a + 1) * (y.1 + y.2)) := by ring
    have hv' : Mmin.v (α • (1 - x.1, 1 - x.2) + β • (1 - y.1, 1 - y.2)) ≤
        α * Mmin.v (1 - x.1, 1 - x.2) + β * Mmin.v (1 - y.1, 1 - y.2) := by
      exact hv
    have hc1 : α * Mmin.v (1, 1) + β * Mmin.v (1, 1) = Mmin.v (1, 1) := by linear_combination Mmin.v (1, 1) * hαβ
    linarith
  have hUDiff : ∀ x ∈ unitOpenSquare, DifferentiableAt ℝ U x := fun x hx => by
    have hx' : (1 - x.1, 1 - x.2) ∈ unitOpenSquare :=
      ⟨⟨by linarith [hx.1.2], by linarith [hx.1.1]⟩, ⟨by linarith [hx.2.2], by linarith [hx.2.1]⟩⟩
    have hDflip : DifferentiableAt ℝ (fun z : ℝ × ℝ => (1 - z.1, 1 - z.2)) x :=
      ((differentiableAt_const 1).sub differentiableAt_id.fst).prodMk
        ((differentiableAt_const 1).sub differentiableAt_id.snd)
    have hDlin : DifferentiableAt ℝ (fun z : ℝ × ℝ => (a + 1) * (z.1 + z.2) - Mmin.v (1, 1)) x :=
      ((differentiableAt_const (a + 1)).mul (differentiableAt_id.fst.add differentiableAt_id.snd)).sub
        (differentiableAt_const _)
    exact ((hDiff (1 - x.1, 1 - x.2) hx').comp x hDflip |>.sub (differentiableAt_const _)).add
      ((differentiableAt_const (a + 1)).mul (differentiableAt_id.fst.add differentiableAt_id.snd))
  have hUTend : Filter.Tendsto (fun t : ℝ => U (t, t) / t) (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) := by
    rw [Metric.tendsto_nhdsWithin_nhds]
    intro ε hε
    obtain ⟨δ, hδ, hδq⟩ := Metric.tendsto_nhdsWithin_nhds.mp hqTend (ε / 2) (half_pos hε)
    refine ⟨min (1 / 2) δ, lt_min (by norm_num) hδ, fun t ht hdt => ?_⟩
    rw [Real.dist_eq, abs_lt] at hdt
    have ht0 : 0 < t := ht
    have ht1 : t < 1 / 2 := by linarith [hdt.2, min_le_left (1 / 2 : ℝ) δ]
    have ht_one : t < 1 := ht1.trans (by norm_num)
    have hDiffDiag : ∀ s ∈ Set.Icc (0 : ℝ) t, ContinuousOn (fun s => U (s, s)) (Set.Icc 0 t) ∧
        (∀ s ∈ Set.Ioo (0 : ℝ) t, HasDerivAt (fun u => U (u, u)) (2 * (a + 1 - q (1 - s))) s) := fun _ _ => by
      refine ⟨?_, fun s hs => ?_⟩
      · have hContFlip : Set.MapsTo (fun s : ℝ => (1 - s, 1 - s)) (Set.Icc 0 t) unitClosedSquare := fun s hs =>
          ⟨⟨by linarith [hs.2], by linarith [hs.1]⟩, ⟨by linarith [hs.2], by linarith [hs.1]⟩⟩
        exact ((Mmin.hCont.comp ((continuous_const.sub continuous_id).prodMk
          (continuous_const.sub continuous_id)).continuousOn hContFlip).sub continuousOn_const).add
          ((continuous_const.mul (continuous_id.add continuous_id)).continuousOn)
      · have hs1 : (1 - s, 1 - s) ∈ unitOpenSquare :=
          ⟨⟨by linarith [hs.2], by linarith [hs.1]⟩, ⟨by linarith [hs.2], by linarith [hs.1]⟩⟩
        have hF := (hDiff (1 - s, 1 - s) hs1).hasFDerivAt
        have hLine : HasDerivAt (fun u : ℝ => (1 - u, 1 - u)) (-1, -1) s :=
          ((((hasDerivAt_const s (1 : ℝ)).sub (hasDerivAt_id s)).prodMk
            ((hasDerivAt_const s (1 : ℝ)).sub (hasDerivAt_id s))).congr_of_eventuallyEq
              (Filter.Eventually.of_forall fun _ => rfl)).congr_deriv (by ext <;> ring)
        have hV := hF.comp_hasDerivAt s hLine
        have hAdd : HasDerivAt (fun u : ℝ => (a + 1) * (u + u) - Mmin.v (1, 1)) (2 * (a + 1)) s := by
          have := (((hasDerivAt_id s).add (hasDerivAt_id s)).const_mul (a + 1)).sub (hasDerivAt_const s (Mmin.v (1, 1)))
          exact this.congr_deriv (by ring)
        have hSum : HasDerivAt (fun u : ℝ => U (u, u))
            (fderiv ℝ Mmin.v (1 - s, 1 - s) (-1, -1) + 2 * (a + 1)) s :=
          (hV.add hAdd).congr_of_eventuallyEq (Filter.Eventually.of_forall fun u => by dsimp [U]; ring)
        refine hSum.congr_deriv ?_
        have hsym2 : fderiv ℝ Mmin.v (1 - s, 1 - s) (0, 1) = q (1 - s) := hqSymm (1 - s) hs1.1
        have hsym1 : fderiv ℝ Mmin.v (1 - s, 1 - s) (1, 0) = q (1 - s) := rfl
        have hdecomp : ((-1 : ℝ), (-1 : ℝ)) = (-1 : ℝ) • ((1 : ℝ), (0 : ℝ)) + (-1 : ℝ) • ((0 : ℝ), (1 : ℝ)) := by
          ext <;> simp
        rw [hdecomp, map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul, hsym1, hsym2]
        ring
    have hpair := hDiffDiag 0 ⟨le_rfl, ht0.le⟩
    obtain ⟨ξ, hξ, hMVT⟩ := exists_hasDerivAt_eq_slope (fun s => U (s, s))
      (fun s => 2 * (a + 1 - q (1 - s))) ht0 hpair.1 (fun s hs => hpair.2 s hs)
    have hξ1_lt : 1 - ξ < 1 := by linarith [hξ.1]
    have hξ_dist : dist (1 - ξ) 1 < δ := by
      rw [Real.dist_eq, abs_lt]; constructor <;> linarith [hξ.1, hξ.2, hdt.2, min_le_right (1 / 2 : ℝ) δ]
    have hqBound := hδq hξ1_lt hξ_dist
    rw [Real.dist_eq] at hqBound
    change |q (1 - ξ) - (a + 1)| < ε / 2 at hqBound
    rw [abs_lt] at hqBound
    rw [hUZero, sub_zero] at hMVT
    rw [sub_zero] at hMVT
    rw [Real.dist_eq, sub_zero, ← hMVT]
    have hAbs : |2 * (a + 1 - q (1 - ξ))| < ε := by
      rw [abs_lt]; constructor <;> linarith only [hqBound.1, hqBound.2]
    exact hAbs
  have hLim := (ne_vertex_uniform_gradient_limit hUZero hUMono).2 hUTend 1 zero_lt_one
  obtain ⟨δ, hδ, hδBox⟩ := hLim
  refine ⟨?_, hqTend, ?_⟩
  · exact hDiagCov
  · let r₀ := min (δ / 2) (1 / 2)
    have hr₀0 : 0 < r₀ := lt_min (half_pos hδ.1) (by norm_num)
    have hr₀1 : r₀ ≤ 1 := (min_le_right _ _).trans (by norm_num)
    have hSubG : neQuarterDisk r₀ ⊆ highProductRegion Mmin.v a := by
      intro y hy
      have hyO : y ∈ unitOpenSquare := hy.1
      have hSqLt : (y.1 - 1) ^ 2 + (y.2 - 1) ^ 2 < r₀ ^ 2 := hy.2
      have hSq1 : (1 - y.1) ^ 2 < δ ^ 2 := by
        have hm1 : (1 - y.1) ^ 2 ≤ (y.1 - 1) ^ 2 + (y.2 - 1) ^ 2 := by nlinarith [sq_nonneg (y.2 - 1)]
        have hr0d : r₀ < δ := (min_le_left _ _).trans_lt (half_lt_self hδ.1)
        exact hm1.trans_lt (hSqLt.trans (by nlinarith [hr₀0, hδ.1]))
      have hSq2 : (1 - y.2) ^ 2 < δ ^ 2 := by
        have hm2 : (1 - y.2) ^ 2 ≤ (y.1 - 1) ^ 2 + (y.2 - 1) ^ 2 := by nlinarith [sq_nonneg (y.1 - 1)]
        have hr0d : r₀ < δ := (min_le_left _ _).trans_lt (half_lt_self hδ.1)
        exact hm2.trans_lt (hSqLt.trans (by nlinarith [hr₀0, hδ.1]))
      have hxBox : (1 - y.1, 1 - y.2) ∈ Set.Ioo 0 δ ×ˢ Set.Ioo 0 δ := by
        refine ⟨⟨sub_pos.mpr hyO.1.2, ?_⟩, ⟨sub_pos.mpr hyO.2.2, ?_⟩⟩ <;>
          nlinarith [sq_nonneg (1 - y.1), sq_nonneg (1 - y.2), hδ.1]
      have hxO : (1 - y.1, 1 - y.2) ∈ unitOpenSquare :=
        ⟨⟨sub_pos.mpr hyO.1.2, by linarith [hyO.1.1]⟩, ⟨sub_pos.mpr hyO.2.2, by linarith [hyO.2.1]⟩⟩
      have hSubU := convex_hasFDerivAt_isSubgrad2D hUConv hUDiff hxO
      have hGradU := hδBox (1 - y.1, 1 - y.2) hxBox (grad2D U (1 - y.1, 1 - y.2)) hSubU
      have hUGradId : grad2D U (1 - y.1, 1 - y.2) =
          (a + 1 - (grad2D Mmin.v y).1, a + 1 - (grad2D Mmin.v y).2) := by
        have hF := (hDiff y hyO).hasFDerivAt
        have hFlip : HasFDerivAt (fun z : ℝ × ℝ => (1 - z.1, 1 - z.2))
            ((-ContinuousLinearMap.fst ℝ ℝ ℝ).prod (-ContinuousLinearMap.snd ℝ ℝ ℝ)) (1 - y.1, 1 - y.2) :=
          ((ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt (x := (1 - y.1, 1 - y.2)) |>.const_sub 1).prodMk
            ((ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt (x := (1 - y.1, 1 - y.2)) |>.const_sub 1)
        have hFy : HasFDerivAt Mmin.v (fderiv ℝ Mmin.v y) (1 - (1 - y.1, 1 - y.2).1, 1 - (1 - y.1, 1 - y.2).2) := by
          convert hF using 2
          · ring
          · ring
        have hCompV := hFy.comp (1 - y.1, 1 - y.2) hFlip
        have hLinU : HasFDerivAt (fun z : ℝ × ℝ => (a + 1) * (z.1 + z.2) - Mmin.v (1, 1))
            ((a + 1) • ContinuousLinearMap.fst ℝ ℝ ℝ + (a + 1) • ContinuousLinearMap.snd ℝ ℝ ℝ) (1 - y.1, 1 - y.2) := by
          have h1 := ((ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt (x := (1 - y.1, 1 - y.2))).add
            ((ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt (x := (1 - y.1, 1 - y.2)))
          refine ((h1.const_mul (a + 1)).sub (hasFDerivAt_const _ _)).congr_fderiv ?_
          apply ContinuousLinearMap.ext; intro z; simp [smul_eq_mul]
        have hAll : HasFDerivAt U
            ((fderiv ℝ Mmin.v y).comp ((-ContinuousLinearMap.fst ℝ ℝ ℝ).prod (-ContinuousLinearMap.snd ℝ ℝ ℝ)) +
              ((a + 1) • ContinuousLinearMap.fst ℝ ℝ ℝ + (a + 1) • ContinuousLinearMap.snd ℝ ℝ ℝ)) (1 - y.1, 1 - y.2) := by
          exact (hCompV.add hLinU).congr_of_eventuallyEq (Filter.Eventually.of_forall fun z => by dsimp [U]; ring)
        unfold grad2D
        change (fderiv ℝ U (1 - y.1, 1 - y.2) (1, 0), fderiv ℝ U (1 - y.1, 1 - y.2) (0, 1)) = _
        rw [hAll.fderiv]
        have hNeg1 : ((-1 : ℝ), (0 : ℝ)) = -((1 : ℝ), (0 : ℝ)) := by ext <;> simp
        have hNeg2 : ((0 : ℝ), (-1 : ℝ)) = -((0 : ℝ), (1 : ℝ)) := by ext <;> simp
        simp only [add_apply, ContinuousLinearMap.comp_apply, ContinuousLinearMap.prod_apply,
          neg_apply, ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd',
          smul_apply, smul_eq_mul, neg_zero, hNeg1, hNeg2, map_neg]
        ext <;> simp <;> ring
      rw [hUGradId] at hGradU
      exact ⟨hyO, by linarith [hGradU.2.1], by linarith [hGradU.2.2.2]⟩
    have hBdd : BddAbove {r ∈ Set.Ioc (0 : ℝ) 1 | neQuarterDisk r ⊆ highProductRegion Mmin.v a} :=
      ⟨1, fun r hr => hr.1.2⟩
    have hMem0 : r₀ ∈ {r ∈ Set.Ioc (0 : ℝ) 1 | neQuarterDisk r ⊆ highProductRegion Mmin.v a} :=
      ⟨⟨hr₀0, hr₀1⟩, hSubG⟩
    have hRpos : 0 < neMaxRadius Mmin.v a := hr₀0.trans_le (le_csSup hBdd hMem0)
    have hRle1 : neMaxRadius Mmin.v a ≤ 1 := csSup_le ⟨r₀, hMem0⟩ fun r hr => hr.1.2
    have hRsub : neQuarterDisk (neMaxRadius Mmin.v a) ⊆ highProductRegion Mmin.v a := by
      intro y hy
      have hyDist : √((y.1 - 1) ^ 2 + (y.2 - 1) ^ 2) < neMaxRadius Mmin.v a :=
        Real.sqrt_lt' hRpos |>.2 hy.2
      obtain ⟨r, hrMem, hlt⟩ := (lt_csSup_iff hBdd ⟨r₀, hMem0⟩).1 hyDist
      have hsq : (y.1 - 1) ^ 2 + (y.2 - 1) ^ 2 < r ^ 2 := by
        have hs0 : 0 ≤ √((y.1 - 1) ^ 2 + (y.2 - 1) ^ 2) := Real.sqrt_nonneg _
        calc (y.1 - 1) ^ 2 + (y.2 - 1) ^ 2 = (√((y.1 - 1) ^ 2 + (y.2 - 1) ^ 2)) ^ 2 :=
              (Real.sq_sqrt (add_nonneg (sq_nonneg _) (sq_nonneg _))).symm
          _ < r ^ 2 := by nlinarith
      exact hrMem.2 ⟨hy.1, hsq⟩
    exact ⟨⟨r₀, ⟨hr₀0, hr₀1⟩, hSubG⟩, hRpos, hRle1, hRsub⟩

/-- **Section 3 Borel Measurable Height Selector (`τ(b)`)**:
since `s ↦ v(1, s) - b * s` is continuous on the compact interval `[0, 1]`, `saturatedEastHeight v b`
attains the minimum (`IsCompact.exists_isMinOn`), is monotone nondecreasing in `b`, and hence is
automatically Borel measurable (`Monotone.measurable`)! -/
theorem saturatedEastHeight_mono_measurable_and_contact
    {v : ℝ × ℝ → ℝ} (hvCont : ContinuousOn v unitClosedSquare) :
    (∀ b : ℝ, saturatedEastHeight v b ∈ Set.Icc (0 : ℝ) 1 ∧
      ∀ t ∈ Set.Icc (0 : ℝ) 1,
        v (1, saturatedEastHeight v b) - b * saturatedEastHeight v b ≤ v (1, t) - b * t) ∧
    Monotone (saturatedEastHeight v) ∧
    Measurable (saturatedEastHeight v) := by
  have hContE : ∀ b : ℝ, ContinuousOn (fun s : ℝ => v (1, s) - b * s) (Set.Icc 0 1) := by
    intro b
    have hMap : Set.MapsTo (fun s : ℝ => ((1 : ℝ), s)) (Set.Icc 0 1) unitClosedSquare := fun s hs =>
      ⟨⟨zero_le_one, le_rfl⟩, hs⟩
    exact (hvCont.comp (continuous_const.prodMk continuous_id).continuousOn hMap).sub
      (continuous_const.mul continuous_id).continuousOn
  have hMem : ∀ b : ℝ, saturatedEastHeight v b ∈ Set.Icc (0 : ℝ) 1 ∧
      ∀ t ∈ Set.Icc (0 : ℝ) 1,
        v (1, saturatedEastHeight v b) - b * saturatedEastHeight v b ≤ v (1, t) - b * t := by
    intro b
    let S := {s ∈ Set.Icc (0 : ℝ) 1 | ∀ t ∈ Set.Icc (0 : ℝ) 1, v (1, s) - b * s ≤ v (1, t) - b * t}
    obtain ⟨s₀, hs₀I, hs₀Min⟩ := isCompact_Icc.exists_isMinOn ⟨(0 : ℝ), le_rfl, zero_le_one⟩ (hContE b)
    have hNE : S.Nonempty := ⟨s₀, hs₀I, fun t ht => hs₀Min ht⟩
    have hCr : Continuous (fun x : Set.Icc (0 : ℝ) 1 => v (1, x.1) - b * x.1) :=
      continuousOn_iff_continuous_domRestrict.mp (hContE b)
    have hSubEq : S = Subtype.val '' {x : Set.Icc (0 : ℝ) 1 | v (1, x.1) - b * x.1 ≤ v (1, s₀) - b * s₀} := by
      ext s
      constructor
      · intro ⟨hsI, hsM⟩
        exact ⟨⟨s, hsI⟩, hsM s₀ hs₀I, rfl⟩
      · rintro ⟨⟨s', hs'I⟩, hs'le, rfl⟩
        exact ⟨hs'I, fun t ht => hs'le.trans (hs₀Min ht)⟩
    have hClosed : IsClosed S := by
      rw [hSubEq]
      exact (isClosed_Icc.isClosedEmbedding_subtypeVal).isClosed_iff_image_isClosed.mp
        (isClosed_Iic.preimage hCr)
    exact hClosed.csInf_mem hNE (bddBelow_Icc.mono fun _ hx => hx.1)
  have hMono : Monotone (saturatedEastHeight v) := by
    intro b₁ b₂ hle
    rcases eq_or_lt_of_le hle with rfl | hlt
    · exact le_rfl
    · have hm1 := (hMem b₁).2 (saturatedEastHeight v b₂) (hMem b₂).1
      have hm2 := (hMem b₂).2 (saturatedEastHeight v b₁) (hMem b₁).1
      have hMul : 0 ≤ (b₂ - b₁) * (saturatedEastHeight v b₂ - saturatedEastHeight v b₁) := by linarith
      have hSub := nonneg_of_mul_nonneg_right hMul (sub_pos.mpr hlt)
      linarith
  exact ⟨hMem, hMono, hMono.measurable⟩

/-- **Section 3 Signed-Measure Localization Theorem**:
applying the balancing pushforward identity separately on the positive and negative sign sets
`E⁺ = E ∩ {d ≥ 0}` and `E⁻ = E ∩ {d ≤ 0}` forces `d = 0` almost everywhere on `E`. -/
theorem signed_measure_localization_zero
    {α : Type*} [MeasurableSpace α] {μ : Measure α} {E : Set α}
    {d : α → ℝ} (hE : MeasurableSet E) (hdMeas : Measurable d) (hInt : IntegrableOn d E μ)
    (hPosZero : ∫ x in E ∩ {x | 0 ≤ d x}, d x ∂μ = 0)
    (hNegZero : ∫ x in E ∩ {x | d x ≤ 0}, d x ∂μ = 0) :
    ∀ᵐ x ∂(μ.restrict E), d x = 0 := by
  have hmP : MeasurableSet (E ∩ {x | 0 ≤ d x}) := hE.inter (measurableSet_Ici.preimage hdMeas)
  have hmN : MeasurableSet (E ∩ {x | d x ≤ 0}) := hE.inter (measurableSet_Iic.preimage hdMeas)
  have hIpos : IntegrableOn d (E ∩ {x | 0 ≤ d x}) μ := hInt.mono_set Set.inter_subset_left
  have hIneg : IntegrableOn (fun x => -d x) (E ∩ {x | d x ≤ 0}) μ := (hInt.mono_set Set.inter_subset_left).neg
  have hAEpos : ∀ᵐ x ∂(μ.restrict (E ∩ {x | 0 ≤ d x})), 0 ≤ d x :=
    ae_restrict_of_forall_mem hmP fun _ hx => hx.2
  have hAEneg : ∀ᵐ x ∂(μ.restrict (E ∩ {x | d x ≤ 0})), 0 ≤ -d x :=
    ae_restrict_of_forall_mem hmN fun _ hx => neg_nonneg.mpr hx.2
  have hZpos : ∀ᵐ x ∂(μ.restrict (E ∩ {x | 0 ≤ d x})), d x = 0 :=
    (setIntegral_eq_zero_iff_of_nonneg_ae hAEpos hIpos).mp hPosZero
  have hNegIntZero : ∫ x in E ∩ {x | d x ≤ 0}, -d x ∂μ = 0 := by
    rw [integral_neg, hNegZero, neg_zero]
  have hZneg : ∀ᵐ x ∂(μ.restrict (E ∩ {x | d x ≤ 0})), -d x = 0 :=
    (setIntegral_eq_zero_iff_of_nonneg_ae hAEneg hIneg).mp hNegIntZero
  have hU : E ⊆ (E ∩ {x | 0 ≤ d x}) ∪ (E ∩ {x | d x ≤ 0}) := fun x hx => by
    rcases le_total 0 (d x) with h | h
    · exact Or.inl ⟨hx, h⟩
    · exact Or.inr ⟨hx, h⟩
  rw [ae_iff] at hZpos hZneg ⊢
  have hNull : μ.restrict E {x | d x ≠ 0} = 0 := by
    have h1 : (μ.restrict ((E ∩ {x | 0 ≤ d x}) ∪ (E ∩ {x | d x ≤ 0}))) {x | d x ≠ 0} ≤
        (μ.restrict (E ∩ {x | 0 ≤ d x})) {x | d x ≠ 0} + (μ.restrict (E ∩ {x | d x ≤ 0})) {x | d x ≠ 0} :=
      (Measure.restrict_union_le (μ := μ) _ _) {x | d x ≠ 0}
    have h2 : (μ.restrict (E ∩ {x | d x ≤ 0})) {x | d x ≠ 0} = 0 := by
      convert hZneg using 2
      ext x; simp [neg_eq_zero]
    rw [hZpos, h2, add_zero] at h1
    exact le_antisymm ((Measure.restrict_mono hU le_rfl _).trans h1) bot_le
  exact hNull

/-- **Section 4 Complex-Analysis Quarter-Turn Cancellation**:
if `h : ℂ → ℂ` is holomorphic on `Metric.ball 0 R` (`0 < R`) and invariant under quarter-turn
rotation `h (I * z) = h z`, then both its second and third complex derivatives vanish at `0`:
`f 0 = 0` and `deriv f 0 = 0` for `f := deriv (deriv h)` (and `deriv^[2] h 0 = 0 ∧ deriv^[3] h 0 = 0`). -/
theorem holomorphic_quarter_turn_kills_second_and_third_deriv
    {h : ℂ → ℂ} {R : ℝ} (hR : 0 < R)
    (hh : DifferentiableOn ℂ h (Metric.ball 0 R))
    (hTurn : ∀ z ∈ Metric.ball 0 R, h (Complex.I * z) = h z) :
    let f := deriv (deriv h)
    f 0 = 0 ∧ deriv f 0 = 0 ∧ (deriv^[2] h) 0 = 0 ∧ (deriv^[3] h) 0 = 0 := by
  intro f
  have hh1 : DifferentiableOn ℂ (deriv h) (Metric.ball 0 R) := hh.deriv Metric.isOpen_ball
  have hh2 : DifferentiableOn ℂ (deriv (deriv h)) (Metric.ball 0 R) := hh1.deriv Metric.isOpen_ball
  have hTurnBall : ∀ z ∈ Metric.ball (0 : ℂ) R, Complex.I * z ∈ Metric.ball (0 : ℂ) R := fun z hz => by
    rw [Metric.mem_ball, dist_zero_right] at hz ⊢
    simpa [norm_mul, Complex.norm_I] using hz
  have hD1 : ∀ z ∈ Metric.ball (0 : ℂ) R, deriv h (Complex.I * z) * Complex.I = deriv h z := by
    intro z hz
    have hDcomp : HasDerivAt (fun w : ℂ => h (Complex.I * w)) (deriv h (Complex.I * z) * Complex.I) z := by
      have hm : HasDerivAt (fun w : ℂ => Complex.I * w) Complex.I z := by
        simpa using (hasDerivAt_id z).const_mul Complex.I
      exact (hh.differentiableAt (Metric.isOpen_ball.mem_nhds (hTurnBall z hz))).hasDerivAt.comp z hm
    have hEqEv : (fun w : ℂ => h (Complex.I * w)) =ᶠ[nhds z] h :=
      Filter.eventuallyEq_of_mem (Metric.isOpen_ball.mem_nhds hz) fun w hw => hTurn w hw
    rw [← hDcomp.deriv, hEqEv.deriv_eq]
  have hD2 : ∀ z ∈ Metric.ball (0 : ℂ) R, -f (Complex.I * z) = f z := by
    intro z hz
    have hDcomp : HasDerivAt (fun w : ℂ => deriv h (Complex.I * w) * Complex.I)
        ((f (Complex.I * z) * Complex.I) * Complex.I) z := by
      have hm : HasDerivAt (fun w : ℂ => Complex.I * w) Complex.I z := by
        simpa using (hasDerivAt_id z).const_mul Complex.I
      have hc := (hh1.differentiableAt (Metric.isOpen_ball.mem_nhds (hTurnBall z hz))).hasDerivAt.comp z hm
      exact hc.mul_const Complex.I
    have hEqEv : (fun w : ℂ => deriv h (Complex.I * w) * Complex.I) =ᶠ[nhds z] deriv h :=
      Filter.eventuallyEq_of_mem (Metric.isOpen_ball.mem_nhds hz) fun w hw => hD1 w hw
    have hMulI : (f (Complex.I * z) * Complex.I) * Complex.I = -f (Complex.I * z) := by
      calc (f (Complex.I * z) * Complex.I) * Complex.I
          = f (Complex.I * z) * (Complex.I * Complex.I) := by ring
        _ = f (Complex.I * z) * (-1) := by rw [Complex.I_mul_I]
        _ = -f (Complex.I * z) := by ring
    rw [hMulI] at hDcomp
    change -f (Complex.I * z) = deriv (deriv h) z
    rw [← hDcomp.deriv, hEqEv.deriv_eq]
  have hf0 : f 0 = 0 := by
    have h0 := hD2 0 (Metric.mem_ball_self hR)
    rw [mul_zero] at h0
    have h2 : (2 : ℂ) * f 0 = 0 := by linear_combination -h0
    exact (mul_eq_zero.mp h2).resolve_left (by norm_num)
  have hD3 : deriv f 0 = 0 := by
    have h0 : (0 : ℂ) ∈ Metric.ball 0 R := Metric.mem_ball_self hR
    have hDcomp : HasDerivAt (fun w : ℂ => -f (Complex.I * w)) (-(deriv f 0 * Complex.I)) 0 := by
      have hm : HasDerivAt (fun w : ℂ => Complex.I * w) Complex.I 0 := by
        simpa using (hasDerivAt_id (0 : ℂ)).const_mul Complex.I
      have h0' : Complex.I * (0 : ℂ) ∈ Metric.ball 0 R := by simpa using h0
      have hc := (hh2.differentiableAt (Metric.isOpen_ball.mem_nhds h0')).hasDerivAt.comp (0 : ℂ) hm
      have hcn : HasDerivAt (fun w : ℂ => -f (Complex.I * w)) (-(deriv f (Complex.I * 0) * Complex.I)) 0 :=
        hc.neg
      simpa [mul_zero] using hcn
    have hEqEv : (fun w : ℂ => -f (Complex.I * w)) =ᶠ[nhds (0 : ℂ)] f :=
      Filter.eventuallyEq_of_mem (Metric.isOpen_ball.mem_nhds h0) fun w hw => hD2 w hw
    have hEqD : -(deriv f 0 * Complex.I) = deriv f 0 := by
      rw [← hDcomp.deriv, hEqEv.deriv_eq]
    have hFac : (1 + Complex.I) * deriv f 0 = 0 := by
      calc (1 + Complex.I) * deriv f 0 = deriv f 0 - -(deriv f 0 * Complex.I) := by ring
        _ = deriv f 0 - deriv f 0 := by rw [hEqD]
        _ = 0 := sub_self _
    have hNe : (1 + Complex.I : ℂ) ≠ 0 := by
      intro h0'
      have hre := congrArg Complex.re h0'
      norm_num at hre
    exact (mul_eq_zero.mp hFac).resolve_left hNe
  exact ⟨hf0, hD3, hf0, hD3⟩

/-- Published MRZ + interior `C^{1,1}` + Weyl reflection analytic package for `Ch45MinimizerAt a`
(`a ≥ 0`), strictly independent of §4.4 upper-edge `C^{1,1}` and containing **ZERO** assumptions
on `1 / 2 ≤ neMaxRadius` or `R ≠ neMaxRadius`! -/
structure Ch45PublishedMRZAndWeylInputs {a : ℝ} (Mmin : Ch45MinimizerAt a) where
  hInteriorDiff : ∀ y ∈ unitOpenSquare, DifferentiableAt ℝ Mmin.v y
  hMRZ_subsingleton : ∀ (c₀ : ℝ) (p : ℝ × ℝ), p ∈ openProductSquare a →
    IsSupportingAffine Mmin.v c₀ p →
    (affineContactSet Mmin.v c₀ p ∩ unitBoundary = ∅) →
    (affineContactSet Mmin.v c₀ p).Subsingleton
  hHighProdOpen : IsOpen (highProductRegion Mmin.v a)
  hGradContOnOpen : ContinuousOn (grad2D Mmin.v) unitOpenSquare
  hGradLipOnSegment : ∀ z y : ℝ × ℝ,
    (∀ s ∈ Set.Icc (0 : ℝ) 1, (1 - s) • z + s • y ∈ highProductRegion Mmin.v a) →
    ((grad2D Mmin.v z).1 - (grad2D Mmin.v y).1) ^ 2 +
      ((grad2D Mmin.v z).2 - (grad2D Mmin.v y).2) ^ 2 ≤
      9 * ((z.1 - y.1) ^ 2 + (z.2 - y.2) ^ 2)
  hWeylDisk : ∀ {R : ℝ}, 0 < R → R < 1 / 2 → neQuarterDisk R ⊆ highProductRegion Mmin.v a →
    ∃ (h : ℂ → ℂ) (h₁₁ h₁₂ h₂₂ : ℝ × ℝ → ℝ),
      DifferentiableOn ℂ h (Metric.ball 0 R) ∧
      (∀ z ∈ Metric.ball 0 R, h (Complex.I * z) = h z) ∧
      (∀ z ∈ Metric.ball 0 R,
        let y := (1 + z.re, 1 + z.im)
        h₁₁ y + h₂₂ y = 3 ∧
        deriv (deriv h) z = { re := h₁₁ y - 3 / 2, im := -h₁₂ y } ∧
        0 ≤ 3 / 2 - √(tracelessModSq (h₁₁ y) (h₁₂ y)) ∧
        3 / 2 + √(tracelessModSq (h₁₁ y) (h₁₂ y)) ≤ 3) ∧
      (∀ y ∈ neQuarterDisk R,
        let r := √((y.1 - 1) ^ 2 + (y.2 - 1) ^ 2)
        ∃ γ₁ γ₂ γ₁' γ₂' : ℝ → ℝ,
          r < R ∧
          γ₁ r = (grad2D Mmin.v y).1 ∧ γ₂ r = (grad2D Mmin.v y).2 ∧
          γ₁ 0 = a + 1 ∧ γ₂ 0 = a + 1 ∧
          γ₁ r - γ₁ 0 = ∫ t in (0 : ℝ)..r, γ₁' t ∧
          γ₂ r - γ₂ 0 = ∫ t in (0 : ℝ)..r, γ₂' t ∧
          IntervalIntegrable γ₁' volume 0 r ∧
          IntervalIntegrable γ₂' volume 0 r ∧
          ∀ t ∈ Set.Icc (0 : ℝ) r, ∃ z : ℂ, ‖z‖ = t ∧ z ∈ Metric.ball 0 R ∧
            |γ₁' t| ≤ 3 / 2 + ‖deriv (deriv h) z‖ ∧
            |γ₂' t| ≤ 3 / 2 + ‖deriv (deriv h) z‖)

private lemma seg_mem_Ioo {a b s : ℝ} (ha : a ∈ Set.Ioo (0 : ℝ) 1)
    (hb : b ∈ Set.Ioo (0 : ℝ) 1) (hs : s ∈ Set.Icc (0 : ℝ) 1) :
    (1 - s) * a + s * b ∈ Set.Ioo (0 : ℝ) 1 := by
  constructor
  · rcases eq_or_lt_of_le hs.1 with rfl | hs0
    · linarith only [ha.1]
    · exact add_pos_of_nonneg_of_pos (mul_nonneg (sub_nonneg.mpr hs.2) ha.1.le) (mul_pos hs0 hb.1)
  · rcases eq_or_lt_of_le hs.2 with rfl | hs1
    · linarith only [hb.2]
    · have hpos : 0 < (1 - s) * (1 - a) + s * (1 - b) :=
        add_pos_of_pos_of_nonneg (mul_pos (sub_pos.mpr hs1) (sub_pos.mpr ha.2))
          (mul_nonneg hs.1 (sub_pos.mpr hb.2).le)
      linarith only [hpos]

private lemma ch45_margin_stays_in_highProd
    {a δ : ℝ} (hδ : 0 < δ) (v : ℝ × ℝ → ℝ) {z yStar : ℝ × ℝ}
    (hyStarO : yStar ∈ unitOpenSquare)
    (hGradZ1 : a + δ ≤ (grad2D v z).1)
    (hGradZ2 : a + δ ≤ (grad2D v z).2)
    (hLip : ((grad2D v z).1 - (grad2D v yStar).1) ^ 2 +
        ((grad2D v z).2 - (grad2D v yStar).2) ^ 2 ≤
        9 * ((z.1 - yStar.1) ^ 2 + (z.2 - yStar.2) ^ 2))
    (hDist : (z.1 - yStar.1) ^ 2 + (z.2 - yStar.2) ^ 2 < (δ / 3) ^ 2) :
    yStar ∈ highProductRegion v a := by
  have hMargin := hessian_op_bound_three_segment_margin
    (g₁ := fun w => (grad2D v w).1) (g₂ := fun w => (grad2D v w).2)
    hδ hGradZ1 hGradZ2 hLip hDist
  exact ⟨hyStarO, hMargin.1, hMargin.2⟩

private lemma ch45_first_exit_seg_stays_in_highProd
    {a : ℝ} (Mmin : Ch45MinimizerAt a) (hPub : Ch45PublishedMRZAndWeylInputs Mmin)
    {δ : ℝ} (hδ : 0 < δ) {z y : ℝ × ℝ}
    (hzO : z ∈ unitOpenSquare) (hyO : y ∈ unitOpenSquare)
    (hzG : z ∈ highProductRegion Mmin.v a)
    (hGradZ1 : a + δ ≤ (grad2D Mmin.v z).1)
    (hGradZ2 : a + δ ≤ (grad2D Mmin.v z).2)
    (hDistYZ : (z.1 - y.1) ^ 2 + (z.2 - y.2) ^ 2 < (δ / 3) ^ 2) :
    y ∈ highProductRegion Mmin.v a := by
  let γ (s : ℝ) : ℝ × ℝ := ((1 - s) * z.1 + s * y.1, (1 - s) * z.2 + s * y.2)
  have hγOpen : ∀ s ∈ Set.Icc (0 : ℝ) 1, γ s ∈ unitOpenSquare := fun s hs =>
    ⟨seg_mem_Ioo hzO.1 hyO.1 hs, seg_mem_Ioo hzO.2 hyO.2 hs⟩
  have hγCont : Continuous γ := by dsimp [γ]; fun_prop
  let E := {s ∈ Set.Icc (0 : ℝ) 1 | γ s ∉ highProductRegion Mmin.v a}
  have hBddE : BddBelow E := ⟨0, fun _ hx => hx.1.1⟩
  by_cases hE : E.Nonempty
  · have hClosedE : IsClosed E := by
      have hPre : IsClosed (γ ⁻¹' (highProductRegion Mmin.v a)ᶜ) :=
        hPub.hHighProdOpen.isClosed_compl.preimage hγCont
      have hEqE : E = Set.Icc 0 1 ∩ (γ ⁻¹' (highProductRegion Mmin.v a)ᶜ) := by
        ext s; simp [E]
      rw [hEqE]
      exact isClosed_Icc.inter hPre
    let sStar := sInf E
    have hsStarMem : sStar ∈ E := hClosedE.csInf_mem hE hBddE
    have hsStar0 : 0 < sStar := by
      have hge0 : 0 ≤ sStar := hsStarMem.1.1
      rcases eq_or_lt_of_le hge0 with h0 | hpos
      · exfalso
        have hγ0 : γ 0 = z := by dsimp [γ]; ext <;> ring
        have hIn : γ 0 ∈ highProductRegion Mmin.v a := by rw [hγ0]; exact hzG
        exact hsStarMem.2 (by rwa [← h0])
      · exact hpos
    have hAllBefore : ∀ s ∈ Set.Ico (0 : ℝ) sStar, γ s ∈ highProductRegion Mmin.v a := by
      intro s ⟨hs0, hsLt⟩
      by_contra hNot
      have hsIcc : s ∈ Set.Icc (0 : ℝ) 1 := ⟨hs0, hsLt.le.trans hsStarMem.1.2⟩
      exact not_lt_of_ge (csInf_le hBddE ⟨hsIcc, hNot⟩) hsLt
    have hSegLip : ∀ s ∈ Set.Ico (0 : ℝ) sStar,
        ((grad2D Mmin.v z).1 - (grad2D Mmin.v (γ s)).1) ^ 2 +
          ((grad2D Mmin.v z).2 - (grad2D Mmin.v (γ s)).2) ^ 2 ≤
          9 * ((z.1 - (γ s).1) ^ 2 + (z.2 - (γ s).2) ^ 2) := by
      intro s hs
      apply hPub.hGradLipOnSegment z (γ s)
      intro u hu
      have hpt : (1 - u) • z + u • γ s = γ (u * s) := by
        ext <;> simp only [Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul, γ] <;> ring
      rw [hpt]
      by_cases hus : u * s < sStar
      · exact hAllBefore (u * s) ⟨mul_nonneg hu.1 hs.1, hus⟩
      · have hus_le : u * s ≤ s := mul_le_of_le_one_left hs.1 hu.2
        exact absurd (hus_le.trans_lt hs.2) hus
    have hLimitAtStar :
        ((grad2D Mmin.v z).1 - (grad2D Mmin.v (γ sStar)).1) ^ 2 +
          ((grad2D Mmin.v z).2 - (grad2D Mmin.v (γ sStar)).2) ^ 2 ≤
          9 * ((z.1 - (γ sStar).1) ^ 2 + (z.2 - (γ sStar).2) ^ 2) := by
      have hOpenQ : IsOpen unitOpenSquare := isOpen_Ioo.prod isOpen_Ioo
      have hGradAt : ContinuousAt (fun s => grad2D Mmin.v (γ s)) sStar :=
        (hPub.hGradContOnOpen.continuousAt (hOpenQ.mem_nhds (hγOpen sStar hsStarMem.1))).comp
          hγCont.continuousAt
      have hLhsAt : ContinuousAt (fun s : ℝ => ((grad2D Mmin.v z).1 - (grad2D Mmin.v (γ s)).1) ^ 2 +
          ((grad2D Mmin.v z).2 - (grad2D Mmin.v (γ s)).2) ^ 2) sStar :=
        ((continuousAt_const.sub (continuous_fst.continuousAt.comp hGradAt)).pow 2).add
          ((continuousAt_const.sub (continuous_snd.continuousAt.comp hGradAt)).pow 2)
      have hRhsAt : ContinuousAt (fun s : ℝ => 9 * ((z.1 - (γ s).1) ^ 2 + (z.2 - (γ s).2) ^ 2)) sStar :=
        continuousAt_const.mul
          (((continuousAt_const.sub (continuous_fst.continuousAt.comp hγCont.continuousAt)).pow 2).add
            ((continuousAt_const.sub (continuous_snd.continuousAt.comp hγCont.continuousAt)).pow 2))
      have hEv : ∀ᶠ s in nhdsWithin sStar (Set.Iio sStar),
          ((grad2D Mmin.v z).1 - (grad2D Mmin.v (γ s)).1) ^ 2 +
            ((grad2D Mmin.v z).2 - (grad2D Mmin.v (γ s)).2) ^ 2 ≤
            9 * ((z.1 - (γ s).1) ^ 2 + (z.2 - (γ s).2) ^ 2) :=
        Filter.eventually_of_mem (Ioo_mem_nhdsLT hsStar0) fun s hs => hSegLip s ⟨hs.1.le, hs.2⟩
      exact le_of_tendsto_of_tendsto
        (hLhsAt.tendsto.mono_left nhdsWithin_le_nhds)
        (hRhsAt.tendsto.mono_left nhdsWithin_le_nhds) hEv
    have hDistZStar : (z.1 - (γ sStar).1) ^ 2 + (z.2 - (γ sStar).2) ^ 2 < (δ / 3) ^ 2 := by
      have hId : (z.1 - (γ sStar).1) ^ 2 + (z.2 - (γ sStar).2) ^ 2 =
          sStar ^ 2 * ((z.1 - y.1) ^ 2 + (z.2 - y.2) ^ 2) := by
        dsimp [γ]; ring
      rw [hId]
      have hsSq : sStar ^ 2 ≤ 1 := by nlinarith only [hsStarMem.1.1, hsStarMem.1.2]
      exact (mul_le_of_le_one_left (add_nonneg (sq_nonneg _) (sq_nonneg _)) hsSq).trans_lt hDistYZ
    exact absurd (ch45_margin_stays_in_highProd hδ Mmin.v (hγOpen sStar hsStarMem.1)
      hGradZ1 hGradZ2 hLimitAtStar hDistZStar) hsStarMem.2
  · have hγ1 : γ 1 = y := by dsimp [γ]; ext <;> ring
    by_contra hNotY
    exact hE ⟨1, ⟨zero_le_one, le_rfl⟩, by rwa [hγ1]⟩

/-- **Section 4 Main Quarter-Disk Continuation Theorem (`1 / 2 ≤ neMaxRadius Mmin.v a`)**
valid for ALL `a ≥ 0`, proved genuinely inside Lean from `Ch45PublishedMRZAndWeylInputs` via
quarter-turn cancellation (`deriv^[2] h 0 = 0`, `deriv^[3] h 0 = 0`), order-two Schwarz bound,
radial gradient oscillation `≤ 2R`, and the topological **first-exit argument** on `[z, y]`! -/
theorem ch45_first_exit_forces_neMaxRadius_ge_half
    {a : ℝ} (Mmin : Ch45MinimizerAt a) (hPub : Ch45PublishedMRZAndWeylInputs Mmin) :
    0 < neMaxRadius Mmin.v a ∧
    neMaxRadius Mmin.v a ≤ 1 ∧
    (1 / 2 ≤ neMaxRadius Mmin.v a) ∧
    (neQuarterDisk (1 / 2) ⊆ highProductRegion Mmin.v a) := by
  have hInit := ch45_diagonal_limit_and_initial_positive_radius Mmin hPub.hInteriorDiff hPub.hMRZ_subsingleton
  have hRpos : 0 < neMaxRadius Mmin.v a := hInit.2.2.2.1
  have hRle1 : neMaxRadius Mmin.v a ≤ 1 := hInit.2.2.2.2.1
  have hDRsub : neQuarterDisk (neMaxRadius Mmin.v a) ⊆ highProductRegion Mmin.v a := hInit.2.2.2.2.2
  have hGeHalf : 1 / 2 ≤ neMaxRadius Mmin.v a := by
    by_contra! hLtHalf
    set R := neMaxRadius Mmin.v a
    obtain ⟨h, h₁₁, h₁₂, h₂₂, hHolo, hTurn, hHess, hRad⟩ := hPub.hWeylDisk hRpos hLtHalf hDRsub
    have hVanish := holomorphic_quarter_turn_kills_second_and_third_deriv hRpos hHolo hTurn
    have hSchwarz := (traceless_hessian_schwarz_lemma_and_eigenvalue_bound.2
      (R := R) (h₁₁ := h₁₁) (h₁₂ := h₁₂) (h₂₂ := h₂₂) hRpos
      ((hHolo.deriv Metric.isOpen_ball).deriv Metric.isOpen_ball) hVanish.1 hVanish.2.1 hHess).1
    let δ := 1 - 2 * R
    have hδ : 0 < δ := by dsimp [δ]; linarith only [hLtHalf]
    let η := min ((1 - R) / 2) (min (R / 4) (δ / 6))
    have hηPos : 0 < η := lt_min (by linarith only [hRle1, hLtHalf]) (lt_min (by linarith only [hRpos]) (by linarith only [hδ]))
    have hRη1 : R + η ≤ 1 := by
      have hm : η ≤ (1 - R) / 2 := min_le_left _ _
      linarith only [hm, hRle1, hLtHalf]
    have hExt : neQuarterDisk (R + η) ⊆ highProductRegion Mmin.v a := by
      intro y hy
      by_cases hyR : (y.1 - 1) ^ 2 + (y.2 - 1) ^ 2 < R ^ 2
      · exact hDRsub ⟨hy.1, hyR⟩
      · let dy := √((y.1 - 1) ^ 2 + (y.2 - 1) ^ 2)
        have hdy_ge : R ≤ dy := by
          have hsq : R ^ 2 ≤ (y.1 - 1) ^ 2 + (y.2 - 1) ^ 2 := not_lt.mp hyR
          have : R = √(R ^ 2) := (Real.sqrt_sq hRpos.le).symm
          rw [this]; exact Real.sqrt_le_sqrt hsq
        have hdy_pos : 0 < dy := hRpos.trans_le hdy_ge
        have hdy_lt : dy < R + η := Real.sqrt_lt' (by linarith only [hRpos, hηPos]) |>.2 hy.2
        let t₀ := R - η / 2
        have hη_le_half : η ≤ (1 - R) / 2 := min_le_left _ _
        have hη_le_R4 : η ≤ R / 4 := (min_le_right _ _).trans (min_le_left _ _)
        have hη_le_d6 : η ≤ δ / 6 := (min_le_right _ _).trans (min_le_right _ _)
        have ht₀0 : 0 < t₀ := by dsimp [t₀]; linarith only [hRpos, hη_le_R4]
        have ht₀R : t₀ < R := by dsimp [t₀]; linarith only [hηPos]
        have ht₀dy : t₀ < dy := ht₀R.trans_le hdy_ge
        let lam := t₀ / dy
        have hlam0 : 0 < lam := div_pos ht₀0 hdy_pos
        have hlam1 : lam < 1 := (div_lt_one hdy_pos).2 ht₀dy
        let z : ℝ × ℝ := (1 + lam * (y.1 - 1), 1 + lam * (y.2 - 1))
        have hzO : z ∈ unitOpenSquare := by
          rcases hy.1 with ⟨⟨hy1a, hy1b⟩, ⟨hy2a, hy2b⟩⟩
          have hz1 : z.1 = (1 - lam) * 1 + lam * y.1 := by dsimp [z]; ring
          have hz2 : z.2 = (1 - lam) * 1 + lam * y.2 := by dsimp [z]; ring
          change z.1 ∈ Set.Ioo 0 1 ∧ z.2 ∈ Set.Ioo 0 1
          rw [hz1, hz2]
          exact ⟨⟨by nlinarith only [hlam0, hlam1, hy1a], by nlinarith only [hlam0, hlam1, hy1b]⟩,
            ⟨by nlinarith only [hlam0, hlam1, hy2a], by nlinarith only [hlam0, hlam1, hy2b]⟩⟩
        have hzSq : (z.1 - 1) ^ 2 + (z.2 - 1) ^ 2 < R ^ 2 := by
          have hdysq : dy ^ 2 = (y.1 - 1) ^ 2 + (y.2 - 1) ^ 2 :=
            Real.sq_sqrt (add_nonneg (sq_nonneg _) (sq_nonneg _))
          have h1 : (z.1 - 1) ^ 2 + (z.2 - 1) ^ 2 = (t₀ / dy) ^ 2 * ((y.1 - 1) ^ 2 + (y.2 - 1) ^ 2) := by
            dsimp [z, lam]; ring
          have h2 : (t₀ / dy) ^ 2 * dy ^ 2 = t₀ ^ 2 := by
            have hne : dy ≠ 0 := hdy_pos.ne'; field_simp [hne]
          rw [h1, ← hdysq, h2]
          exact sq_lt_sq' (by linarith only [ht₀0, hRpos]) ht₀R
        have hzD : z ∈ neQuarterDisk R := ⟨hzO, hzSq⟩
        have hzG : z ∈ highProductRegion Mmin.v a := hDRsub hzD
        have hGradZ : a + δ ≤ (grad2D Mmin.v z).1 ∧ a + δ ≤ (grad2D Mmin.v z).2 := by
          obtain ⟨γ₁, γ₂, γ₁', γ₂', hdzLt, hG1, hG2, h01, h02, hFTC1, hFTC2, hInt1, hInt2, hBndT⟩ :=
            hRad z hzD
          set rz := √((z.1 - 1) ^ 2 + (z.2 - 1) ^ 2)
          have hrz0 : 0 ≤ rz := Real.sqrt_nonneg _
          have hBnd' : ∀ t ∈ Set.Icc (0 : ℝ) rz,
              |γ₁' t| ≤ 3 / 2 + 3 / 2 * (t / R) ^ 2 ∧ |γ₂' t| ≤ 3 / 2 + 3 / 2 * (t / R) ^ 2 := by
            intro t ht
            obtain ⟨w, hwn, hwB, hw1, hw2⟩ := hBndT t ht
            have hSw := hSchwarz w hwB
            rw [hwn] at hSw
            exact ⟨hw1.trans (by linarith only [hSw]), hw2.trans (by linarith only [hSw])⟩
          have hC3 := ne_quarter_disk_continuation_radius_ge_half.2.2.1 a R rz γ₁ γ₂ γ₁' γ₂'
            hRpos hLtHalf hrz0 hdzLt.le h01 h02 hFTC1 hFTC2 hInt1 hInt2 hBnd'
          rw [hG1, hG2] at hC3
          exact ⟨hC3.2.2.1, hC3.2.2.2.1⟩
        have hDistYZ : (z.1 - y.1) ^ 2 + (z.2 - y.2) ^ 2 < (δ / 3) ^ 2 := by
          have hdysq : dy ^ 2 = (y.1 - 1) ^ 2 + (y.2 - 1) ^ 2 :=
            Real.sq_sqrt (add_nonneg (sq_nonneg _) (sq_nonneg _))
          have hDiffSq : (z.1 - y.1) ^ 2 + (z.2 - y.2) ^ 2 = (dy - t₀) ^ 2 := by
            have h1 : (z.1 - y.1) ^ 2 + (z.2 - y.2) ^ 2 = ((t₀ - dy) / dy) ^ 2 * ((y.1 - 1) ^ 2 + (y.2 - 1) ^ 2) := by
              have hne : dy ≠ 0 := hdy_pos.ne'
              dsimp [z, lam]; field_simp [hne]; ring
            have h2 : ((t₀ - dy) / dy) ^ 2 * dy ^ 2 = (dy - t₀) ^ 2 := by
              have hne : dy ≠ 0 := hdy_pos.ne'; field_simp [hne]; ring
            rw [h1, ← hdysq, h2]
          have hdt0 : 0 ≤ dy - t₀ := sub_nonneg.mpr ht₀dy.le
          have hdtLt : dy - t₀ < δ / 3 := by
            have hEq : dy - t₀ = (dy - R) + η / 2 := by dsimp [t₀]; ring
            linarith only [hEq, hdy_lt, hη_le_d6, hδ]
          rw [hDiffSq]
          exact sq_lt_sq' (by linarith only [hdt0, hδ]) hdtLt
        exact ch45_first_exit_seg_stays_in_highProd Mmin hPub hδ hzO hy.1 hzG hGradZ.1 hGradZ.2 hDistYZ
    let S_ne : Set ℝ := {r ∈ Set.Ioc (0 : ℝ) 1 | neQuarterDisk r ⊆ highProductRegion Mmin.v a}
    have hBddS : BddAbove S_ne := ⟨1, fun r hr => hr.1.2⟩
    have hMemExt : R + η ∈ S_ne := ⟨⟨by linarith only [hRpos, hηPos], hRη1⟩, hExt⟩
    have hLeSup : R + η ≤ neMaxRadius Mmin.v a := le_csSup hBddS hMemExt
    have hR_eq : R = neMaxRadius Mmin.v a := rfl
    linarith only [hLeSup, hR_eq, hηPos]
  exact ⟨hRpos, hRle1, hGeHalf, fun y hy => hDRsub ⟨hy.1, hy.2.trans_le (pow_le_pow_left₀ (by norm_num) hGeHalf 2)⟩⟩

end F06FormalEconLab.Ch4
