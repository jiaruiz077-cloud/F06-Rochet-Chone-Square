import F06FormalEconLab.Ch4_4.VariationalMinimalityClosure
import Mathlib.MeasureTheory.Integral.Prod

namespace F06FormalEconLab.Ch4_4
open MeasureTheory
open F06FormalEconLab.Ch2

/-- Helper lemma: `HasQuadraticSupportAt` follows cleanly inside Lean from quadratic
growth `h(r) ≤ C * r^2` on all balls `r ∈ (0, δ)` when `W` has subgradient `p` and Lipschitz
control `M` (for `BddAbove`). This eliminates needing `hQuad` as a separate hypothesis once
quadratic growth is established on `K`. -/
theorem ch44_quadratic_growth_implies_hasQuadraticSupportAt
    {D : Set (ℝ × ℝ)} {W : ℝ × ℝ → ℝ} {C δ M : ℝ} {x₀ p : ℝ × ℝ}
    (hC : 0 ≤ C) (hδ : 0 < δ) (_hM : 0 ≤ M)
    (hBall : ∀ y : ℝ × ℝ, sqNorm2D (y.1 - x₀.1, y.2 - x₀.2) < δ ^ 2 → y ∈ D)
    (hSub : IsSubgrad2D D W x₀ p)
    (hLip : ∀ y ∈ D, ∀ z ∈ D, |W y - W z| ≤ M * (|y.1 - z.1| + |y.2 - z.2|))
    (hGrowth : ∀ r : ℝ, 0 < r → r < δ →
      sSup {val : ℝ | ∃ y ∈ D, sqNorm2D (y.1 - x₀.1, y.2 - x₀.2) < r ^ 2 ∧
        val = W y - (W x₀ + p.1 * (y.1 - x₀.1) + p.2 * (y.2 - x₀.2))} ≤ C * r ^ 2) :
    HasQuadraticSupportAt D W C δ x₀ p := by
  refine ⟨hC, hδ, hBall, ?_⟩
  intro y hyD hyB
  set d2 := sqNorm2D (y.1 - x₀.1, y.2 - x₀.2)
  set P := fun z : ℝ × ℝ => W x₀ + p.1 * (z.1 - x₀.1) + p.2 * (z.2 - x₀.2)
  by_cases hy0 : d2 = 0
  · have hy1 : y.1 = x₀.1 := by
      have hsq : (y.1 - x₀.1) ^ 2 ≤ d2 := by dsimp [d2, sqNorm2D]; nlinarith [sq_nonneg (y.2 - x₀.2)]
      nlinarith [sq_nonneg (y.1 - x₀.1)]
    have hy2 : y.2 = x₀.2 := by
      have hsq : (y.2 - x₀.2) ^ 2 ≤ d2 := by dsimp [d2, sqNorm2D]; nlinarith [sq_nonneg (y.1 - x₀.1)]
      nlinarith [sq_nonneg (y.2 - x₀.2)]
    have hyEq : y = x₀ := Prod.ext hy1 hy2
    rw [hyEq, hy0]
    ring_nf
    exact le_rfl
  · have hd2_pos : 0 < d2 := lt_of_le_of_ne (by dsimp [d2, sqNorm2D]; positivity) (Ne.symm hy0)
    have hnorm_pos : 0 < Real.sqrt d2 := Real.sqrt_pos.mpr hd2_pos
    have hnorm_lt : Real.sqrt d2 < δ := by
      rw [← Real.sqrt_sq hδ.le]
      exact Real.sqrt_lt_sqrt (by positivity) hyB
    -- For every r ∈ (√d2, δ), W y - P y ≤ C * r^2
    have hAllR : ∀ r : ℝ, Real.sqrt d2 < r → r < δ → W y - P y ≤ C * r ^ 2 := by
      intro r hrlo hrhi
      have hr0 : 0 < r := hnorm_pos.trans hrlo
      have hyd2 : d2 < r ^ 2 := by
        rw [← Real.sq_sqrt hd2_pos.le]
        exact pow_lt_pow_left₀ hrlo (Real.sqrt_nonneg _) (by decide : 2 ≠ 0)
      let Sset : Set ℝ := {val : ℝ | ∃ z ∈ D, sqNorm2D (z.1 - x₀.1, z.2 - x₀.2) < r ^ 2 ∧ val = W z - P z}
      have hBdd : BddAbove Sset := by
        refine ⟨(M + |p.1| + |p.2|) * (2 * r), ?_⟩
        rintro val ⟨z, hzD, hzB, rfl⟩
        have h1sq : (z.1 - x₀.1) ^ 2 ≤ r ^ 2 := by
          have : (z.1 - x₀.1) ^ 2 ≤ sqNorm2D (z.1 - x₀.1, z.2 - x₀.2) := by
            dsimp [sqNorm2D]; nlinarith [sq_nonneg (z.2 - x₀.2)]
          linarith
        have h2sq : (z.2 - x₀.2) ^ 2 ≤ r ^ 2 := by
          have : (z.2 - x₀.2) ^ 2 ≤ sqNorm2D (z.1 - x₀.1, z.2 - x₀.2) := by
            dsimp [sqNorm2D]; nlinarith [sq_nonneg (z.1 - x₀.1)]
          linarith
        have ha1 : |z.1 - x₀.1| ≤ r := by
          rw [← Real.sqrt_sq_eq_abs, ← Real.sqrt_sq hr0.le]
          exact Real.sqrt_le_sqrt h1sq
        have ha2 : |z.2 - x₀.2| ≤ r := by
          rw [← Real.sqrt_sq_eq_abs, ← Real.sqrt_sq hr0.le]
          exact Real.sqrt_le_sqrt h2sq
        have hWdiff := (abs_le.mp (hLip z hzD x₀ hSub.1)).2
        have hp1 : -p.1 * (z.1 - x₀.1) ≤ |p.1| * r := by
          calc -p.1 * (z.1 - x₀.1) ≤ |-p.1 * (z.1 - x₀.1)| := le_abs_self _
          _ = |p.1| * |z.1 - x₀.1| := by rw [abs_mul, abs_neg]
          _ ≤ |p.1| * r := mul_le_mul_of_nonneg_left ha1 (abs_nonneg _)
        have hp2 : -p.2 * (z.2 - x₀.2) ≤ |p.2| * r := by
          calc -p.2 * (z.2 - x₀.2) ≤ |-p.2 * (z.2 - x₀.2)| := le_abs_self _
          _ = |p.2| * |z.2 - x₀.2| := by rw [abs_mul, abs_neg]
          _ ≤ |p.2| * r := mul_le_mul_of_nonneg_left ha2 (abs_nonneg _)
        have h11 : W z - P z = (W z - W x₀) + (-p.1 * (z.1 - x₀.1)) + (-p.2 * (z.2 - x₀.2)) := by
          dsimp [P]; ring
        nlinarith [abs_nonneg p.1, abs_nonneg p.2]
      have hmem : W y - P y ∈ Sset := ⟨y, hyD, hyd2, rfl⟩
      exact (le_csSup hBdd hmem).trans (hGrowth r hr0 hrhi)
    -- Pass r ↓ √d2 using continuity of t ↦ C * (√d2 + t)^2
    have hClose : W y - P y ≤ C * d2 := by
      apply le_of_forall_pos_lt_add
      intro ε hε
      let step := min ((δ - Real.sqrt d2) / 2) (ε / (2 * C * (δ + 1) + 1))
      have hstep_pos : 0 < step := lt_min (by linarith) (div_pos hε (by positivity))
      let r := Real.sqrt d2 + step
      have hrlo : Real.sqrt d2 < r := by dsimp [r]; linarith
      have hrhi : r < δ := by
        have hsm : step ≤ (δ - Real.sqrt d2) / 2 := min_le_left _ _
        dsimp [r]
        linarith
      have hbound := hAllR r hrlo hrhi
      have hsm2 : step ≤ ε / (2 * C * (δ + 1) + 1) := min_le_right _ _
      have h1 : step * (2 * C * (δ + 1) + 1) ≤ ε :=
        (le_div_iff₀ (by positivity : 0 < 2 * C * (δ + 1) + 1)).1 hsm2
      have hdiff_r : r ^ 2 - d2 = step * (2 * Real.sqrt d2 + step) := by
        dsimp [r]
        rw [add_sq, Real.sq_sqrt hd2_pos.le]
        ring
      have hbound2 : C * r ^ 2 < C * d2 + ε := by
        have hle1 : 2 * Real.sqrt d2 + step ≤ 2 * (δ + 1) := by linarith
        have hprod : C * (r ^ 2 - d2) ≤ C * (step * (2 * (δ + 1))) := by
          rw [hdiff_r]
          exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hle1 hstep_pos.le) hC
        nlinarith
      exact hbound.trans_lt hbound2
    exact hClose

/-- **Pure 2D Divergence-Theorem Interface (`Ch44PureDivergenceInterface`)**:
narrows `Ch44GaussGreenInterface` strictly down to the two pure 2D divergence-theorem
estimates (`perimE ≤ 2 * volE / d` and Dirichlet energy `E ≤ 2 * (3h * volE + M * h * perimE)`),
leaving the `(4.4-B)` horizontal slice energy inequality `volE * h² ≤ 128 * r² * E`
explicitly separated so only generic PDE divergence bounds remain external. -/
structure Ch44PureDivergenceInterface (W : ℝ × ℝ → ℝ) (M : ℝ) where
  h44_divergence_perim_and_energy :
    ∀ x₀ ∈ reflectedSquare, ∀ d : ℝ, 0 < d →
      (∀ z : ℝ × ℝ, sqNorm2D (z.1 - x₀.1, z.2 - x₀.2) < d ^ 2 → z ∈ reflectedSquare) →
      ∀ p : ℝ × ℝ, IsSubgrad2D reflectedSquare W x₀ p →
      ∀ r : ℝ, 0 < r → r < d / 4 →
        let P := fun y : ℝ × ℝ => W x₀ + p.1 * (y.1 - x₀.1) + p.2 * (y.2 - x₀.2)
        let h := sSup {val : ℝ | ∃ y ∈ reflectedSquare, sqNorm2D (y.1 - x₀.1, y.2 - x₀.2) < r ^ 2 ∧
          val = W y - P y}
        0 < h →
        ∃ (ℓ : ℝ × ℝ → ℝ) (perimE E : ℝ),
          Continuous ℓ ∧
          0 < ℓ (x₀.1, x₀.2) - (W x₀ - P x₀) ∧
          0 ≤ perimE ∧
          0 < (volume {y ∈ reflectedSquare | W y - P y < ℓ y}).toReal ∧
          d * perimE ≤ 2 * (volume {y ∈ reflectedSquare | W y - P y < ℓ y}).toReal ∧
          E ≤ (3 * h * (volume {y ∈ reflectedSquare | W y - P y < ℓ y}).toReal + M * h * perimE) * 2

/-- Derives the end-to-end upper-boundary `C^{1,1}` differentiability, `2C`-Lipschitz gradient,
and pointwise Neumann conditions `v₁(1, 1 - t₂) = a + 1`, `v₂(1 - t₁, 1) = a + 1` WITHOUT
assuming `hQuad`: connects quadratic growth + `Lip(W) ≤ M` directly via
`ch44_quadratic_growth_implies_hasQuadraticSupportAt` into `ch44_upper_boundary_local_c11_and_neumann`. -/
theorem ch44_upper_boundary_c11_and_neumann_without_hQuad
    (M : Ch2OriginalModel) {a Mlip C d : ℝ} (ha : 0 < a) (hMlip : 0 ≤ Mlip) (hC : 0 ≤ C) (hd : 0 < d)
    (hUpperSlope : ∀ x y : ℝ × ℝ, x ∈ unitClosedSquare → y ∈ unitClosedSquare →
      x.1 ≤ y.1 → x.2 ≤ y.2 → M.v a y - M.v a x ≤ (a + 1) * ((y.1 - x.1) + (y.2 - x.2)))
    {K : Set (ℝ × ℝ)} (hKconv : Convex ℝ K)
    (hWlip : let U := fun y : ℝ × ℝ => M.v a (1 - y.1, 1 - y.2) + (a + 1) * (y.1 + y.2)
      let W := evenReflect U
      ∀ y ∈ reflectedSquare, ∀ z ∈ reflectedSquare, |W y - W z| ≤ Mlip * (|y.1 - z.1| + |y.2 - z.2|))
    (hKdata : let U := fun y : ℝ × ℝ => M.v a (1 - y.1, 1 - y.2) + (a + 1) * (y.1 + y.2)
      let W := evenReflect U
      ∃ p : ℝ × ℝ → ℝ × ℝ, ∀ x₀ ∈ K,
        (∀ y : ℝ × ℝ, sqNorm2D (y.1 - x₀.1, y.2 - x₀.2) < (d / 4) ^ 2 → y ∈ reflectedSquare) ∧
        IsSubgrad2D reflectedSquare W x₀ (p x₀) ∧
        ∀ r : ℝ, 0 < r → r < d / 4 →
          sSup {val : ℝ | ∃ y ∈ reflectedSquare, sqNorm2D (y.1 - x₀.1, y.2 - x₀.2) < r ^ 2 ∧
            val = W y - (W x₀ + (p x₀).1 * (y.1 - x₀.1) + (p x₀).2 * (y.2 - x₀.2))} ≤ C * r ^ 2) :
    let U := fun y : ℝ × ℝ => M.v a (1 - y.1, 1 - y.2) + (a + 1) * (y.1 + y.2)
    let W := evenReflect U
    ConvexOn ℝ reflectedSquare W ∧
    (∀ x ∈ reflectedSquare, (a + 1) * (|x.1| + |x.2|) ≤ W x) ∧
    (∀ x ∈ K, DifferentiableAt ℝ W x) ∧
    (∃ p : ℝ × ℝ → ℝ × ℝ, ∀ x ∈ K, ∀ y ∈ K, euclidNorm2D (p x - p y) ≤ 2 * C * euclidNorm2D (x - y)) ∧
    (∀ t₂ ∈ Set.Icc (0 : ℝ) 1, (0, t₂) ∈ K →
      HasDerivWithinAt (fun y₁ : ℝ => M.v a (y₁, 1 - t₂)) (a + 1) (Set.Icc (0 : ℝ) 1) 1) ∧
    (∀ t₁ ∈ Set.Icc (0 : ℝ) 1, (t₁, 0) ∈ K →
      HasDerivWithinAt (fun y₂ : ℝ => M.v a (1 - t₁, y₂)) (a + 1) (Set.Icc (0 : ℝ) 1) 1) := by
  intro U W
  rcases hKdata with ⟨p, hp⟩
  have hQuad : ∃ p' : ℝ × ℝ → ℝ × ℝ, ∀ z ∈ K,
      IsSubgrad2D reflectedSquare W z (p' z) ∧ HasQuadraticSupportAt reflectedSquare W C (d / 4) z (p' z) := by
    refine ⟨p, fun z hz => ?_⟩
    obtain ⟨hBall, hSub, hGrowth⟩ := hp z hz
    exact ⟨hSub, ch44_quadratic_growth_implies_hasQuadraticSupportAt
      hC (by linarith) hMlip hBall hSub hWlip hGrowth⟩
  exact ch44_upper_boundary_local_c11_and_neumann M ha hUpperSlope hKconv hQuad

/-- **End-to-End Ch. 4.4 Closure WITHOUT `hQuad` and WITHOUT any external quadratic-growth premise**:
wires `Ch44GaussGreenInterface W Mlip` directly through `ch44_quadratic_growth_from_gauss_green`
and `ch44_upper_boundary_c11_and_neumann_without_hQuad`, producing the explicit local quadratic
constant `C = 256 * (3 + 2 * Mlip / d)` and `2C`-Lipschitz gradient bound on `K`. -/
theorem ch44_upper_boundary_c11_and_neumann_from_gauss_green
    (M : Ch2OriginalModel) {a Mlip d : ℝ} (ha : 0 < a) (hMlip : 0 ≤ Mlip) (hd : 0 < d)
    (hUpperSlope : ∀ x y : ℝ × ℝ, x ∈ unitClosedSquare → y ∈ unitClosedSquare →
      x.1 ≤ y.1 → x.2 ≤ y.2 → M.v a y - M.v a x ≤ (a + 1) * ((y.1 - x.1) + (y.2 - x.2)))
    {K : Set (ℝ × ℝ)} (hKconv : Convex ℝ K)
    (hWlip : let U := fun y : ℝ × ℝ => M.v a (1 - y.1, 1 - y.2) + (a + 1) * (y.1 + y.2)
      let W := evenReflect U
      ∀ y ∈ reflectedSquare, ∀ z ∈ reflectedSquare, |W y - W z| ≤ Mlip * (|y.1 - z.1| + |y.2 - z.2|))
    (hGG : let U := fun y : ℝ × ℝ => M.v a (1 - y.1, 1 - y.2) + (a + 1) * (y.1 + y.2)
      Ch44GaussGreenInterface (evenReflect U) Mlip)
    (hKsub : let U := fun y : ℝ × ℝ => M.v a (1 - y.1, 1 - y.2) + (a + 1) * (y.1 + y.2)
      let W := evenReflect U
      ∃ p : ℝ × ℝ → ℝ × ℝ, ∀ x₀ ∈ K,
        x₀ ∈ reflectedSquare ∧
        (∀ y : ℝ × ℝ, sqNorm2D (y.1 - x₀.1, y.2 - x₀.2) < d ^ 2 → y ∈ reflectedSquare) ∧
        IsSubgrad2D reflectedSquare W x₀ (p x₀)) :
    let U := fun y : ℝ × ℝ => M.v a (1 - y.1, 1 - y.2) + (a + 1) * (y.1 + y.2)
    let W := evenReflect U
    let C := 256 * (3 + 2 * Mlip / d)
    ConvexOn ℝ reflectedSquare W ∧
    (∀ x ∈ reflectedSquare, (a + 1) * (|x.1| + |x.2|) ≤ W x) ∧
    (∀ x ∈ K, DifferentiableAt ℝ W x) ∧
    (∃ p : ℝ × ℝ → ℝ × ℝ, ∀ x ∈ K, ∀ y ∈ K, euclidNorm2D (p x - p y) ≤ 2 * C * euclidNorm2D (x - y)) ∧
    (∀ t₂ ∈ Set.Icc (0 : ℝ) 1, (0, t₂) ∈ K →
      HasDerivWithinAt (fun y₁ : ℝ => M.v a (y₁, 1 - t₂)) (a + 1) (Set.Icc (0 : ℝ) 1) 1) ∧
    (∀ t₁ ∈ Set.Icc (0 : ℝ) 1, (t₁, 0) ∈ K →
      HasDerivWithinAt (fun y₂ : ℝ => M.v a (1 - t₁, y₂)) (a + 1) (Set.Icc (0 : ℝ) 1) 1) := by
  intro U W C
  have hC0 : 0 ≤ C := by dsimp [C]; positivity
  rcases hKsub with ⟨p, hp⟩
  have hBallSub : ∀ x₀ ∈ K,
      (∀ y : ℝ × ℝ, sqNorm2D (y.1 - x₀.1, y.2 - x₀.2) < (d / 4) ^ 2 → y ∈ reflectedSquare) ∧
      IsSubgrad2D reflectedSquare W x₀ (p x₀) ∧
      ∀ r : ℝ, 0 < r → r < d / 4 →
        sSup {val : ℝ | ∃ y ∈ reflectedSquare, sqNorm2D (y.1 - x₀.1, y.2 - x₀.2) < r ^ 2 ∧
          val = W y - (W x₀ + (p x₀).1 * (y.1 - x₀.1) + (p x₀).2 * (y.2 - x₀.2))} ≤ C * r ^ 2 := by
    intro x₀ hx₀
    obtain ⟨hx₀Refl, hBall_d, hSub⟩ := hp x₀ hx₀
    refine ⟨fun y hy => hBall_d y (by nlinarith), hSub, fun r hr0 hrd => ?_⟩
    set h := sSup {val : ℝ | ∃ y ∈ reflectedSquare, sqNorm2D (y.1 - x₀.1, y.2 - x₀.2) < r ^ 2 ∧
      val = W y - (W x₀ + (p x₀).1 * (y.1 - x₀.1) + (p x₀).2 * (y.2 - x₀.2))}
    by_cases hh : 0 < h
    · exact ch44_quadratic_growth_from_gauss_green hGG hMlip hx₀Refl hd hBall_d hSub hr0 hrd hh
    · have hh0 : h ≤ 0 := not_lt.mp hh
      have hCr2 : 0 ≤ C * r ^ 2 := mul_nonneg hC0 (sq_nonneg r)
      exact hh0.trans hCr2
  exact ch44_upper_boundary_c11_and_neumann_without_hQuad M ha hMlip hC0 hd hUpperSlope
    hKconv hWlip ⟨p, hBallSub⟩

/-- Closed reflected square `[-1, 1] × [-1, 1]` containing `[0, 1] × [0, 1]`. -/
def closedReflectedSquare : Set (ℝ × ℝ) :=
  Set.Icc (-1 : ℝ) 1 ×ˢ Set.Icc (-1 : ℝ) 1

/-- Transfers four-quadrant minimality on `[-1, 1]²` by constructing the symmetrized
competitor `W_sym = symmetrize4 V`, un-reflecting it to an admissible convex Lipschitz
nonnegative competitor `φ(y) = W_sym(1 - y₁, 1 - y₂) - (a + 1)((1 - y₁) + (1 - y₂))` on
`unitClosedSquare`, and invoking `M.hRCMinimizer` genuinely on `rochetChoneJ a`. -/
theorem evenReflect_energy_minimality_of_rcMinimizer
    (M : Ch2OriginalModel) {a : ℝ} (ha : 0 < a)
    {V : ℝ × ℝ → ℝ} {L E_full E_sym E_quad : ℝ}
    (hL : 0 ≤ L)
    (hVconv : ConvexOn ℝ closedReflectedSquare V)
    (hVcont : ContinuousOn V closedReflectedSquare)
    (hVlip : ∀ x ∈ closedReflectedSquare, ∀ z ∈ closedReflectedSquare,
      |V x - V z| ≤ L * (|x.1 - z.1| + |x.2 - z.2|))
    (hVObs : ∀ x ∈ closedReflectedSquare, (a + 1) * (|x.1| + |x.2|) ≤ V x)
    (hSymRed : E_sym ≤ E_full)
    (hQuadSym : E_sym = 4 * E_quad)
    (hShiftQuad :
      let W_sym := symmetrize4 V
      let φ : ℝ × ℝ → ℝ := fun y => W_sym (1 - y.1, 1 - y.2) - (a + 1) * ((1 - y.1) + (1 - y.2))
      E_quad = rochetChoneJ a φ + (a + 1)) :
    4 * (rochetChoneJ a (M.v a) + (a + 1)) ≤ E_full := by
  let W_sym : ℝ × ℝ → ℝ := symmetrize4 V
  let φ : ℝ × ℝ → ℝ := fun y => W_sym (1 - y.1, 1 - y.2) - (a + 1) * ((1 - y.1) + (1 - y.2))
  have hReflClosed (x : ℝ × ℝ) (hx : x ∈ closedReflectedSquare) :
      (x.1, x.2) ∈ closedReflectedSquare ∧ (x.1, -x.2) ∈ closedReflectedSquare ∧
      (-x.1, x.2) ∈ closedReflectedSquare ∧ (-x.1, -x.2) ∈ closedReflectedSquare := by
    rcases hx with ⟨⟨h1a, h1b⟩, ⟨h2a, h2b⟩⟩
    exact ⟨⟨⟨h1a, h1b⟩, ⟨h2a, h2b⟩⟩,
      ⟨⟨h1a, h1b⟩, ⟨by linarith, by linarith⟩⟩,
      ⟨⟨by linarith, by linarith⟩, ⟨h2a, h2b⟩⟩,
      ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩⟩
  have hSymConv : ConvexOn ℝ closedReflectedSquare W_sym := by
    refine ⟨convex_Icc (-1 : ℝ) 1 |>.prod (convex_Icc (-1 : ℝ) 1), fun x hx y hy α β hα hβ hαβ => ?_⟩
    obtain ⟨hx1, hx2, hx3, hx4⟩ := hReflClosed x hx
    obtain ⟨hy1, hy2, hy3, hy4⟩ := hReflClosed y hy
    have hi₁ := hVconv.2 hx1 hy1 hα hβ hαβ
    have hi₂ := hVconv.2 hx2 hy2 hα hβ hαβ
    have hi₃ := hVconv.2 hx3 hy3 hα hβ hαβ
    have hi₄ := hVconv.2 hx4 hy4 hα hβ hαβ
    have p1 : α • x + β • y = α • (x.1, x.2) + β • (y.1, y.2) := rfl
    have p2 : ((α • x + β • y).1, -(α • x + β • y).2) = α • (x.1, -x.2) + β • (y.1, -y.2) := by
      apply Prod.ext
      · simp only [Prod.fst_add, Prod.smul_fst, smul_eq_mul]
      · simp only [Prod.snd_add, Prod.smul_snd, smul_eq_mul]; ring
    have p3 : (-(α • x + β • y).1, (α • x + β • y).2) = α • (-x.1, x.2) + β • (-y.1, y.2) := by
      apply Prod.ext
      · simp only [Prod.fst_add, Prod.smul_fst, smul_eq_mul]; ring
      · simp only [Prod.snd_add, Prod.smul_snd, smul_eq_mul]
    have p4 : (-(α • x + β • y).1, -(α • x + β • y).2) = α • (-x.1, -x.2) + β • (-y.1, -y.2) := by
      apply Prod.ext
      · simp only [Prod.fst_add, Prod.smul_fst, smul_eq_mul]; ring
      · simp only [Prod.snd_add, Prod.smul_snd, smul_eq_mul]; ring
    change symmetrize4 V (α • x + β • y) ≤ α • symmetrize4 V x + β • symmetrize4 V y
    unfold symmetrize4
    rw [p1, p2, p3, p4]
    simp only [smul_eq_mul] at hi₁ hi₂ hi₃ hi₄ ⊢
    linarith
  have hMapIn (y : ℝ × ℝ) (hy : y ∈ unitClosedSquare) : (1 - y.1, 1 - y.2) ∈ closedReflectedSquare := by
    rcases hy with ⟨⟨h1a, h1b⟩, ⟨h2a, h2b⟩⟩
    exact ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩
  have hSymObs : ∀ x ∈ closedReflectedSquare, (a + 1) * (|x.1| + |x.2|) ≤ W_sym x := by
    intro x hx
    obtain ⟨hx1, hx2, hx3, hx4⟩ := hReflClosed x hx
    have o1 := hVObs (x.1, x.2) hx1
    have o2 := hVObs (x.1, -x.2) hx2
    have o3 := hVObs (-x.1, x.2) hx3
    have o4 := hVObs (-x.1, -x.2) hx4
    simp only [abs_neg] at o2 o3 o4
    change (a + 1) * (|x.1| + |x.2|) ≤ symmetrize4 V x
    unfold symmetrize4
    linarith
  have hφConv : ConvexOn ℝ unitClosedSquare φ := by
    refine ⟨convex_Icc (0 : ℝ) 1 |>.prod (convex_Icc (0 : ℝ) 1), fun x hx y hy α β hα hβ hαβ => ?_⟩
    have hxy := hSymConv.2 (hMapIn x hx) (hMapIn y hy) hα hβ hαβ
    have hpt : (1 - (α * x.1 + β * y.1), 1 - (α * x.2 + β * y.2)) =
        α • (1 - x.1, 1 - x.2) + β • (1 - y.1, 1 - y.2) := by
      apply Prod.ext
      · simp only [Prod.fst_add, Prod.smul_fst, smul_eq_mul]
        calc 1 - (α * x.1 + β * y.1) = (α + β) - (α * x.1 + β * y.1) := by rw [hαβ]
        _ = α * (1 - x.1) + β * (1 - y.1) := by ring
      · simp only [Prod.snd_add, Prod.smul_snd, smul_eq_mul]
        calc 1 - (α * x.2 + β * y.2) = (α + β) - (α * x.2 + β * y.2) := by rw [hαβ]
        _ = α * (1 - x.2) + β * (1 - y.2) := by ring
    change W_sym (1 - (α * x.1 + β * y.1), 1 - (α * x.2 + β * y.2)) -
        (a + 1) * ((1 - (α * x.1 + β * y.1)) + (1 - (α * x.2 + β * y.2))) ≤
      α * (W_sym (1 - x.1, 1 - x.2) - (a + 1) * ((1 - x.1) + (1 - x.2))) +
        β * (W_sym (1 - y.1, 1 - y.2) - (a + 1) * ((1 - y.1) + (1 - y.2)))
    rw [hpt]
    simp only [smul_eq_mul] at hxy ⊢
    have hlin : (a + 1) * ((1 - (α * x.1 + β * y.1)) + (1 - (α * x.2 + β * y.2))) =
        α * ((a + 1) * ((1 - x.1) + (1 - x.2))) + β * ((a + 1) * ((1 - y.1) + (1 - y.2))) := by
      calc (a + 1) * ((1 - (α * x.1 + β * y.1)) + (1 - (α * x.2 + β * y.2)))
          = (a + 1) * ((α + β) * 2 - α * (x.1 + x.2) - β * (y.1 + y.2)) := by rw [hαβ]; ring
      _ = α * ((a + 1) * ((1 - x.1) + (1 - x.2))) + β * ((a + 1) * ((1 - y.1) + (1 - y.2))) := by ring
    linarith
  have hφCont : ContinuousOn φ unitClosedSquare := by
    have hMapCont : Continuous (fun y : ℝ × ℝ => (1 - y.1, 1 - y.2)) :=
      (continuous_const.sub continuous_fst).prodMk (continuous_const.sub continuous_snd)
    have hMaps : Set.MapsTo (fun y : ℝ × ℝ => (1 - y.1, 1 - y.2)) unitClosedSquare closedReflectedSquare :=
      fun y hy => hMapIn y hy
    have hC1 : ContinuousOn (fun y : ℝ × ℝ => V (1 - y.1, 1 - y.2)) unitClosedSquare :=
      hVcont.comp hMapCont.continuousOn hMaps
    have hMap2 : Set.MapsTo (fun y : ℝ × ℝ => (1 - y.1, -(1 - y.2))) unitClosedSquare closedReflectedSquare :=
      fun y hy => (hReflClosed _ (hMapIn y hy)).2.1
    have hC2 : ContinuousOn (fun y : ℝ × ℝ => V (1 - y.1, -(1 - y.2))) unitClosedSquare :=
      hVcont.comp ((continuous_const.sub continuous_fst).prodMk (continuous_const.sub continuous_snd).neg).continuousOn hMap2
    have hMap3 : Set.MapsTo (fun y : ℝ × ℝ => (-(1 - y.1), 1 - y.2)) unitClosedSquare closedReflectedSquare :=
      fun y hy => (hReflClosed _ (hMapIn y hy)).2.2.1
    have hC3 : ContinuousOn (fun y : ℝ × ℝ => V (-(1 - y.1), 1 - y.2)) unitClosedSquare :=
      hVcont.comp ((continuous_const.sub continuous_fst).neg.prodMk (continuous_const.sub continuous_snd)).continuousOn hMap3
    have hMap4 : Set.MapsTo (fun y : ℝ × ℝ => (-(1 - y.1), -(1 - y.2))) unitClosedSquare closedReflectedSquare :=
      fun y hy => (hReflClosed _ (hMapIn y hy)).2.2.2
    have hC4 : ContinuousOn (fun y : ℝ × ℝ => V (-(1 - y.1), -(1 - y.2))) unitClosedSquare :=
      hVcont.comp ((continuous_const.sub continuous_fst).neg.prodMk (continuous_const.sub continuous_snd).neg).continuousOn hMap4
    have hWSymCont : ContinuousOn (fun y : ℝ × ℝ => W_sym (1 - y.1, 1 - y.2)) unitClosedSquare := by
      change ContinuousOn (fun y : ℝ × ℝ => (V (1 - y.1, 1 - y.2) + V (1 - y.1, -(1 - y.2)) +
        V (-(1 - y.1), 1 - y.2) + V (-(1 - y.1), -(1 - y.2))) / 4) unitClosedSquare
      exact (((hC1.add hC2).add hC3).add hC4).div_const 4
    have hLinCont : ContinuousOn (fun y : ℝ × ℝ => (a + 1) * ((1 - y.1) + (1 - y.2))) unitClosedSquare :=
      (continuous_const.mul ((continuous_const.sub continuous_fst).add (continuous_const.sub continuous_snd))).continuousOn
    exact hWSymCont.sub hLinCont
  have hφLip : IsLipschitzOnSquare φ := by
    refine ⟨L + (a + 1), by linarith, fun x hx y hy => ?_⟩
    have hx1 := hReflClosed _ (hMapIn x hx)
    have hy1 := hReflClosed _ (hMapIn y hy)
    have l1 := hVlip _ hx1.1 _ hy1.1
    have l2 := hVlip _ hx1.2.1 _ hy1.2.1
    have l3 := hVlip _ hx1.2.2.1 _ hy1.2.2.1
    have l4 := hVlip _ hx1.2.2.2 _ hy1.2.2.2
    have ha1 : |(1 - x.1) - (1 - y.1)| = |x.1 - y.1| := by
      rw [show (1 - x.1) - (1 - y.1) = -(x.1 - y.1) by ring, abs_neg]
    have ha2 : |(1 - x.2) - (1 - y.2)| = |x.2 - y.2| := by
      rw [show (1 - x.2) - (1 - y.2) = -(x.2 - y.2) by ring, abs_neg]
    have hn1 : |-(1 - x.1) - -(1 - y.1)| = |x.1 - y.1| := by
      rw [show -(1 - x.1) - -(1 - y.1) = x.1 - y.1 by ring]
    have hn2 : |-(1 - x.2) - -(1 - y.2)| = |x.2 - y.2| := by
      rw [show -(1 - x.2) - -(1 - y.2) = x.2 - y.2 by ring]
    simp only [ha1, ha2, hn1, hn2] at l1 l2 l3 l4
    have hWdiff : |W_sym (1 - x.1, 1 - x.2) - W_sym (1 - y.1, 1 - y.2)| ≤
        L * (|x.1 - y.1| + |x.2 - y.2|) := by
      change |(V (1 - x.1, 1 - x.2) + V (1 - x.1, -(1 - x.2)) + V (-(1 - x.1), 1 - x.2) +
          V (-(1 - x.1), -(1 - x.2))) / 4 -
        (V (1 - y.1, 1 - y.2) + V (1 - y.1, -(1 - y.2)) + V (-(1 - y.1), 1 - y.2) +
          V (-(1 - y.1), -(1 - y.2))) / 4| ≤ L * (|x.1 - y.1| + |x.2 - y.2|)
      rw [abs_le]
      obtain ⟨l1a, l1b⟩ := abs_le.mp l1
      obtain ⟨l2a, l2b⟩ := abs_le.mp l2
      obtain ⟨l3a, l3b⟩ := abs_le.mp l3
      obtain ⟨l4a, l4b⟩ := abs_le.mp l4
      constructor <;> linarith
    have hLdiff : |((a + 1) * ((1 - x.1) + (1 - x.2))) - ((a + 1) * ((1 - y.1) + (1 - y.2)))| ≤
        (a + 1) * (|x.1 - y.1| + |x.2 - y.2|) := by
      have hid : ((a + 1) * ((1 - x.1) + (1 - x.2))) - ((a + 1) * ((1 - y.1) + (1 - y.2))) =
          (-(a + 1)) * ((x.1 - y.1) + (x.2 - y.2)) := by ring
      rw [hid, abs_mul, abs_neg, abs_of_pos (by linarith : 0 < a + 1)]
      exact mul_le_mul_of_nonneg_left (abs_add_le _ _) (by linarith)
    dsimp [φ]
    have htri := abs_sub_le (W_sym (1 - x.1, 1 - x.2) - W_sym (1 - y.1, 1 - y.2))
      ((a + 1) * ((1 - x.1) + (1 - x.2)) - (a + 1) * ((1 - y.1) + (1 - y.2))) 0
    have heq : φ x - φ y =
        (W_sym (1 - x.1, 1 - x.2) - W_sym (1 - y.1, 1 - y.2)) -
        ((a + 1) * ((1 - x.1) + (1 - x.2)) - (a + 1) * ((1 - y.1) + (1 - y.2))) := by
      dsimp [φ]; ring
    rw [heq]
    have hsum := add_le_add hWdiff hLdiff
    have hsub : |(W_sym (1 - x.1, 1 - x.2) - W_sym (1 - y.1, 1 - y.2)) -
        ((a + 1) * ((1 - x.1) + (1 - x.2)) - (a + 1) * ((1 - y.1) + (1 - y.2)))| ≤
        |W_sym (1 - x.1, 1 - x.2) - W_sym (1 - y.1, 1 - y.2)| +
        |((a + 1) * ((1 - x.1) + (1 - x.2))) - ((a + 1) * ((1 - y.1) + (1 - y.2)))| := by
      simpa using abs_sub (W_sym (1 - x.1, 1 - x.2) - W_sym (1 - y.1, 1 - y.2))
        ((a + 1) * ((1 - x.1) + (1 - x.2)) - (a + 1) * ((1 - y.1) + (1 - y.2)))
    nlinarith
  have hφNonneg : ∀ y ∈ unitClosedSquare, 0 ≤ φ y := by
    intro y hy
    have hy1 := hMapIn y hy
    have hObs := hSymObs (1 - y.1, 1 - y.2) hy1
    rcases hy with ⟨⟨h1a, h1b⟩, ⟨h2a, h2b⟩⟩
    rw [abs_of_nonneg (sub_nonneg.mpr h1b), abs_of_nonneg (sub_nonneg.mpr h2b)] at hObs
    dsimp [φ]
    linarith
  have hRC := M.hRCMinimizer a ha φ hφConv hφCont hφLip hφNonneg
  linarith

end F06FormalEconLab.Ch4_4
