import F06FormalEconLab.Ch2.RochetChoneVariational
import F06FormalEconLab.Ch2.VariationalGrounding
import F06FormalEconLab.Ch2.MRZCoreClosure
import F06FormalEconLab.Ch2.ThresholdMain

/-!
# Clean MRZ v4 Threshold Closure (P0-B)

This module constructs `Ch2CleanOriginalModel`, reducing the Ch. 2 external MRZ assumptions to
only **unconditional** published statements from McCann–Rochet–Zhang v4 (`arXiv:2412.15505v4`):

1. **`hSymm` eliminated**: Derived unconditionally (`clean_symm_of_unique_minimizer`) from uniqueness of
   the Rochet–Choné minimizer (`hRCMinimizerUnique`) and coordinate-swap invariance of `rochetChoneJ`.
2. **`hZeroDiagNbhd` eliminated**: Derived (`clean_zeroDiagNbhd_of_mrz_thm1_1_1`) from MRZ v4
   **Theorem 1.1(1)** dichotomy (`Z = {v_a = 0}` either meets the open square or has positive 1D
   boundary measure `ℋ¹(Z) > 0`), together with symmetry, convexity, and monotonicity.
3. **`hMRZ_DiagLeafStructure` + `E.Finite` eliminated**: Replaced by MRZ v4 **Theorem 1.1(2)+(3)**
   pointwise partition on the open diagonal `(0, 1)` (`Ω₀ ∪ Ω₂ ∪ Ω₁`) plus diagonal `C¹` regularity.
   We **construct** the exceptional transition set `E ⊆ {t₀, t_*}` of at most two
   points (`E.Finite` proved constructively), proving `clean_diagSecondDerivBound` under
   `¬ HasPaidTwoEndedChord (v_a)`, `toCh2OriginalModel`, and `unique_critical_threshold_of_clean_mrz`.

**Scope note on MRZ v4 Lemma A.1 retraction**: MRZ v4 explicitly retracted global boundary `C^{1,1}(\overline{\Omega})`
for one-ended rays and polyhedra. None of the Ch. 2 hypotheses below invoke `C^{1,1}(\overline{\Omega})` on corners or
one-ended rays — only unconditional MRZ v4 Theorem 1.1, interior diagonal `C¹`, non-flat face rigidity
(Proposition 2.3/2.4 / uniqueness), and Lemma 2.1(21)–(22) / Corollary A.8 variational cut equations.
-/

namespace F06FormalEconLab.Ch2
open MeasureTheory Filter
open scoped Topology

/-- **Clean Ch. 2 Model with Minimal Unconditional MRZ v4 Inputs**:
eliminates `hSymm`, eliminates `hZeroDiagNbhd` in favor of MRZ v4 Theorem 1.1(1),
and eliminates `hMRZ_DiagLeafStructure` + `E.Finite` in favor of pointwise MRZ v4 Theorem 1.1(2)+(3)
along `(0, 1)`. -/
structure Ch2CleanOriginalModel where
  -- (A) Original 2D variational problem & unique minimizer (NO `hSymm`)
  v : ℝ → ℝ × ℝ → ℝ
  hNonneg : ∀ a : ℝ, 0 < a → ∀ y ∈ unitClosedSquare, 0 ≤ v a y
  hConv : ∀ a : ℝ, 0 < a → ConvexOn ℝ unitClosedSquare (v a)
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
  -- (C) Clean Unconditional MRZ v4 Inputs (arXiv:2412.15505v4)
  /-- MRZ v4 Theorem 1.1(1): either `{v_a = 0}` meets `(0, 1)^2` (positive volume `Z = \overline{\Omega}_0`)
  or `{v_a = 0} ⊆ ∂Q` has positive 1D boundary area `ℋ¹(Z) > 0` (hence contains a point `≠ (0, 0)`). -/
  hMRZ_Thm1_1_1_ZeroDichotomy : ∀ a : ℝ, 0 < a →
    (∃ y ∈ unitOpenSquare, v a y = 0) ∨
    (∃ y ∈ unitBoundary, y ≠ (0, 0) ∧ v a y = 0)
  /-- Non-flat face uniqueness / MRZ v4 Proposition 2.3–2.4: any paid supporting affine face has empty interior. -/
  hNoPaid2DFace : ∀ a : ℝ, 0 < a → ∀ (c₀ : ℝ) (p : ℝ × ℝ), p ≠ (0, 0) →
    IsSupportingAffine (v a) c₀ p → interior (affineContactSet (v a) c₀ p) = ∅
  /-- Interior diagonal `C¹` differentiability and directional derivative continuity along `(0, 1)`.
  (Note: strictly interior on `(0, 1)`, NOT MRZ v4 retracted global `C^{1,1}(\overline{\Omega})`.) -/
  hDiagDiff : ∀ a : ℝ, 0 < a → ∀ t ∈ Set.Ioo (0 : ℝ) 1, DifferentiableAt ℝ (v a) (t, t)
  hDiagGradCont : ∀ a : ℝ, 0 < a →
    ContinuousOn (fun t : ℝ => fderiv ℝ (v a) (t, t) (1, 1)) (Set.Ioo 0 1)
  /-- MRZ v4 Lemma 2.1(21)–(22) & Corollary A.8 cut-flux first-variation relations for SW paid chords. -/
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
  /-- MRZ v4 Lemma 2.1(21)–(22) corner cut first-variation inequalities. -/
  hMRZ_Eq1_CornerCut : ∀ (a : ℝ) (c b₁ b₂ : ℝ × ℝ),
    0 < a → IsCornerCutoffChord (v a) c b₁ b₂ →
    0 ≤ rcFirstVarOn (cornerOpenTriangle c b₁ b₂) a (v a) (cornerQuadratic a c) -
      cornerChordFlux c b₁ b₂ (cornerQuadratic a c) ∧
    rcFirstVarOn (cornerOpenTriangle c b₁ b₂) a (v a) (v a) -
      cornerChordFlux c b₁ b₂ (v a) = 0
  /-- MRZ v4 Theorem 1.1(2)+(3) pointwise partition on `(0, 1)`:
  every `(t, t)` with `t ∈ (0, 1)` lies in `Ω₀` (`v_a = 0`), in the smooth `Δv = 3` region `Ω₂`,
  or on a 1D supporting affine leaf `x₀ + ℝ d` hitting `∂Q` (`Ω₁`).
  **No `E` or `E.Finite` hypothesis** is assumed! -/
  hMRZ_Thm1_1_23_Diag : ∀ a : ℝ, 0 < a → ∀ t ∈ Set.Ioo (0 : ℝ) 1,
    (v a (t, t) = 0) ∨
    (∃ α β : ℝ, 2 * α = 3 ∧ 0 ≤ α ^ 2 - β ^ 2 ∧
      HasDerivAt (fun s => fderiv ℝ (v a) (s, s) (1, 1)) (2 * (α + β)) t) ∨
    (∃ (c₀ : ℝ) (p : ℝ × ℝ), p ≠ (0, 0) ∧ IsSupportingAffine (v a) c₀ p ∧
      (t, t) ∈ affineContactSet (v a) c₀ p ∧ 0 < v a (t, t) ∧
      (∃ x₀ d : ℝ × ℝ, d ≠ (0, 0) ∧ ∀ y ∈ affineContactSet (v a) c₀ p, ∃ r : ℝ, y = x₀ + r • d) ∧
      (∃ b ∈ affineContactSet (v a) c₀ p ∩ unitBoundary, b ≠ (t, t)))

/-!
## 1. Elimination of `hSymm` from Uniqueness + Swap Invariance of `rochetChoneJ`
-/

private lemma swap_mem_unitClosedSquare {y : ℝ × ℝ} (hy : y ∈ unitClosedSquare) :
    (y.2, y.1) ∈ unitClosedSquare := ⟨hy.2, hy.1⟩

private lemma convexOn_swap {φ : ℝ × ℝ → ℝ} (hConv : ConvexOn ℝ unitClosedSquare φ) :
    ConvexOn ℝ unitClosedSquare (fun y => φ (y.2, y.1)) := by
  refine ⟨(convex_Icc _ _).prod (convex_Icc _ _), fun x hx y hy α β hα hβ hαβ => ?_⟩
  have hxy := hConv.2 (swap_mem_unitClosedSquare hx) (swap_mem_unitClosedSquare hy) hα hβ hαβ
  exact hxy

private lemma continuousOn_swap {φ : ℝ × ℝ → ℝ} (hCont : ContinuousOn φ unitClosedSquare) :
    ContinuousOn (fun y => φ (y.2, y.1)) unitClosedSquare :=
  hCont.comp continuous_swap.continuousOn (fun _ hy => swap_mem_unitClosedSquare hy)

private lemma isLipschitzOnSquare_swap {φ : ℝ × ℝ → ℝ} (hLip : IsLipschitzOnSquare φ) :
    IsLipschitzOnSquare (fun y => φ (y.2, y.1)) := by
  rcases hLip with ⟨L, hL0, hL⟩
  refine ⟨L, hL0, fun x hx y hy => ?_⟩
  calc |φ (x.2, x.1) - φ (y.2, y.1)|
      ≤ L * (|x.2 - y.2| + |x.1 - y.1|) :=
        hL (x.2, x.1) (swap_mem_unitClosedSquare hx) (y.2, y.1) (swap_mem_unitClosedSquare hy)
    _ = L * (|x.1 - y.1| + |x.2 - y.2|) := by ring

private lemma rochetChoneJ_swap_eq (M : Ch2CleanOriginalModel) {a : ℝ}
    (φ : ℝ × ℝ → ℝ) (hConv : ConvexOn ℝ unitClosedSquare φ)
    (hCont : ContinuousOn φ unitClosedSquare) (hLip : IsLipschitzOnSquare φ) :
    rochetChoneJ a (fun y => φ (y.2, y.1)) = rochetChoneJ a φ := by
  have hmp : MeasurePreserving Prod.swap (volume : Measure (ℝ × ℝ)) volume := by
    rw [Measure.volume_eq_prod]; exact Measure.measurePreserving_swap
  have hPre : Prod.swap ⁻¹' unitOpenSquare = unitOpenSquare := by
    ext y; simp [unitOpenSquare]
  have hmpU : MeasurePreserving Prod.swap (volume.restrict unitOpenSquare) (volume.restrict unitOpenSquare) := by
    simpa only [hPre] using hmp.restrict_preimage_emb MeasurableEquiv.prodComm.measurableEmbedding unitOpenSquare
  have hDiffSwap : ∀ᵐ y ∂(volume.restrict unitOpenSquare), DifferentiableAt ℝ φ (y.2, y.1) :=
    hmpU.quasiMeasurePreserving.ae (M.hRademacher φ hConv hCont hLip)
  let S : ℝ × ℝ →L[ℝ] ℝ × ℝ := ContinuousLinearMap.prod
    (ContinuousLinearMap.snd ℝ ℝ ℝ) (ContinuousLinearMap.fst ℝ ℝ ℝ)
  have hFun : (fun y => φ (y.2, y.1)) = φ ∘ S := rfl
  have hAe : ∀ᵐ y ∂(volume.restrict unitOpenSquare),
      rcIntegrand a (fun z => φ (z.2, z.1)) y = rcIntegrand a φ (Prod.swap y) := by
    filter_upwards [hDiffSwap] with y hy
    have hfd : fderiv ℝ (φ ∘ S) y = (fderiv ℝ φ (y.2, y.1)).comp S :=
      by
        have h := fderiv_comp y hy S.differentiableAt
        rw [S.fderiv] at h
        exact h
    have hgrad : grad2D (fun z => φ (z.2, z.1)) y =
        ((grad2D φ (y.2, y.1)).2, (grad2D φ (y.2, y.1)).1) := by
      rw [hFun]
      ext <;> simp [grad2D, hfd, S]
    dsimp [rcIntegrand]
    rw [hgrad]
    dsimp [sqDist2D, Prod.swap]
    ring
  unfold rochetChoneJ rcEnergyOn
  rw [integral_congr_ae hAe]
  exact hmpU.integral_comp MeasurableEquiv.prodComm.measurableEmbedding (rcIntegrand a φ)

/-- **Symmetry Eliminated**: derived directly from uniqueness of the Rochet–Choné minimizer
(`hRCMinimizerUnique`) and coordinate-swap invariance of `rochetChoneJ`. -/
theorem clean_symm_of_unique_minimizer (M : Ch2CleanOriginalModel) {a : ℝ} (ha : 0 < a) :
    ∀ y ∈ unitClosedSquare, M.v a (y.2, y.1) = M.v a y := by
  let w : ℝ × ℝ → ℝ := fun y => M.v a (y.2, y.1)
  have hConvW := convexOn_swap (M.hConv a ha)
  have hContW := continuousOn_swap (M.hCont a ha)
  have hLipW := isLipschitzOnSquare_swap (M.hLip a ha)
  have hNonnegW : ∀ y ∈ unitClosedSquare, 0 ≤ w y := fun y hy =>
    M.hNonneg a ha (y.2, y.1) (swap_mem_unitClosedSquare hy)
  have hMinW : ∀ φ : ℝ × ℝ → ℝ, ConvexOn ℝ unitClosedSquare φ → ContinuousOn φ unitClosedSquare →
      IsLipschitzOnSquare φ → (∀ y ∈ unitClosedSquare, 0 ≤ φ y) →
      rochetChoneJ a w ≤ rochetChoneJ a φ := by
    intro φ h1 h2 h3 h4
    have hSwapV : rochetChoneJ a w = rochetChoneJ a (M.v a) :=
      rochetChoneJ_swap_eq M (M.v a) (M.hConv a ha) (M.hCont a ha) (M.hLip a ha)
    have hSwapPhi : rochetChoneJ a φ = rochetChoneJ a (fun y => φ (y.2, y.1)) :=
      (rochetChoneJ_swap_eq M φ h1 h2 h3).symm
    rw [hSwapV, hSwapPhi]
    exact M.hRCMinimizer a ha (fun y => φ (y.2, y.1)) (convexOn_swap h1) (continuousOn_swap h2)
      (isLipschitzOnSquare_swap h3) (fun y hy => h4 (y.2, y.1) (swap_mem_unitClosedSquare hy))
  intro y hy
  exact (M.hRCMinimizerUnique a ha.le w hConvW hContW hLipW hNonnegW hMinW y hy).symm

/-!
## 2. Elimination of `hZeroDiagNbhd` from MRZ v4 Theorem 1.1(1)
-/

/-- **Diagonal Zero-Neighborhood Derived from MRZ v4 Theorem 1.1(1)**:
whether `{v_a = 0}` meets `(0, 1)^2` or contains a non-origin boundary point, monotonicity,
symmetry (`clean_symm_of_unique_minimizer`), and convexity produce a full diagonal segment `[0, d]`
on which `v_a (t, t) = 0` (also ruling out pure-boundary zero sets). -/
theorem clean_zeroDiagNbhd_of_mrz_thm1_1_1 (M : Ch2CleanOriginalModel) {a : ℝ} (ha : 0 < a) :
    ∃ d ∈ Set.Ioo (0 : ℝ) 1, ∀ t ∈ Set.Icc (0 : ℝ) d, M.v a (t, t) = 0 := by
  have hSymm := clean_symm_of_unique_minimizer M ha
  have hZeroPt : ∀ {y₀ : ℝ × ℝ}, y₀ ∈ unitClosedSquare → 0 < y₀.1 → 0 < y₀.2 → M.v a y₀ = 0 →
      ∃ d ∈ Set.Ioo (0 : ℝ) 1, ∀ t ∈ Set.Icc (0 : ℝ) d, M.v a (t, t) = 0 := by
    intro y₀ hy₀ h1 h2 hv0
    let d : ℝ := min (min y₀.1 y₀.2) (1 / 2)
    have hdPos : 0 < d := lt_min (lt_min h1 h2) (by norm_num)
    have hdLt1 : d < 1 := lt_of_le_of_lt (min_le_right _ _) (by norm_num)
    refine ⟨d, ⟨hdPos, hdLt1⟩, fun t ht => ?_⟩
    have htSq : (t, t) ∈ unitClosedSquare :=
      ⟨⟨ht.1, ht.2.trans hdLt1.le⟩, ⟨ht.1, ht.2.trans hdLt1.le⟩⟩
    have ht1 : t ≤ y₀.1 := ht.2.trans ((min_le_left _ _).trans (min_le_left _ _))
    have ht2 : t ≤ y₀.2 := ht.2.trans ((min_le_left _ _).trans (min_le_right _ _))
    have hLe := M.hMono a ha (t, t) y₀ htSq hy₀ ht1 ht2
    have hNn := M.hNonneg a ha (t, t) htSq
    linarith
  rcases M.hMRZ_Thm1_1_1_ZeroDichotomy a ha with ⟨y₀, hy₀, hv0⟩ | ⟨y₀, hy₀, hne0, hv0⟩
  · exact hZeroPt ⟨⟨hy₀.1.1.le, hy₀.1.2.le⟩, ⟨hy₀.2.1.le, hy₀.2.2.le⟩⟩ hy₀.1.1 hy₀.2.1 hv0
  · have hy₀Sq := hy₀.1
    have hPosCoord : 0 < y₀.1 ∨ 0 < y₀.2 := by
      by_contra! hle
      have h10 : y₀.1 = 0 := le_antisymm hle.1 hy₀Sq.1.1
      have h20 : y₀.2 = 0 := le_antisymm hle.2 hy₀Sq.2.1
      exact hne0 (Prod.ext h10 h20)
    have hAxisZero : ∀ {s : ℝ}, 0 < s → s ≤ 1 → M.v a (s, 0) = 0 →
        ∃ d ∈ Set.Ioo (0 : ℝ) 1, ∀ t ∈ Set.Icc (0 : ℝ) d, M.v a (t, t) = 0 := by
      intro s hs0 hs1 hvs0
      have hsSq1 : (s, (0 : ℝ)) ∈ unitClosedSquare := ⟨⟨hs0.le, hs1⟩, ⟨le_rfl, zero_le_one⟩⟩
      have hsSq2 : ((0 : ℝ), s) ∈ unitClosedSquare := ⟨⟨le_rfl, zero_le_one⟩, ⟨hs0.le, hs1⟩⟩
      have h0s : M.v a (0, s) = 0 := by simpa using (hSymm (s, 0) hsSq1).trans hvs0
      have hMid : M.v a (s / 2, s / 2) = 0 := by
        have hConvMid := (M.hConv a ha).2 hsSq1 hsSq2 (by norm_num : (0 : ℝ) ≤ 1 / 2)
          (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
        have hPt : (1 / 2 : ℝ) • (s, (0 : ℝ)) + (1 / 2 : ℝ) • ((0 : ℝ), s) = (s / 2, s / 2) := by
          ext <;> simp [smul_eq_mul] <;> ring
        rw [hPt, hvs0, h0s] at hConvMid
        have hMidSq : (s / 2, s / 2) ∈ unitClosedSquare :=
          ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩
        exact le_antisymm (by simpa only [smul_zero, add_zero] using hConvMid)
          (M.hNonneg a ha (s / 2, s / 2) hMidSq)
      exact hZeroPt ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩
        (by linarith) (by linarith) hMid
    rcases hPosCoord with h1 | h2
    · have hMono1 : M.v a (y₀.1, 0) = 0 := by
        have hSq1 : (y₀.1, (0 : ℝ)) ∈ unitClosedSquare := ⟨hy₀Sq.1, ⟨le_rfl, zero_le_one⟩⟩
        have hLe := M.hMono a ha (y₀.1, 0) y₀ hSq1 hy₀Sq le_rfl hy₀Sq.2.1
        linarith [M.hNonneg a ha (y₀.1, 0) hSq1]
      exact hAxisZero h1 hy₀Sq.1.2 hMono1
    · have hMono2 : M.v a (y₀.2, 0) = 0 := by
        have hSq2 : ((0 : ℝ), y₀.2) ∈ unitClosedSquare := ⟨⟨le_rfl, zero_le_one⟩, hy₀Sq.2⟩
        have hLe := M.hMono a ha (0, y₀.2) y₀ hSq2 hy₀Sq hy₀Sq.1.1 le_rfl
        have h02 : M.v a (0, y₀.2) = 0 := by linarith [M.hNonneg a ha (0, y₀.2) hSq2]
        simpa using (hSymm (0, y₀.2) hSq2).trans h02
      exact hAxisZero h2 hy₀Sq.2.2 hMono2

/-!
## 3. Constructive Two-Point Exceptional Set `{t₀, t_*}` & Elimination of `hMRZ_DiagLeafStructure` + `E.Finite`
-/

private lemma diag_hasDerivAt_eval (M : Ch2CleanOriginalModel) {a t : ℝ} (ha : 0 < a)
    (ht : t ∈ Set.Ioo (0 : ℝ) 1) :
    HasDerivAt (fun s => M.v a (s, s)) (fderiv ℝ (M.v a) (t, t) (1, 1)) t := by
  have hPath : HasDerivAt (fun s : ℝ => (s, s)) (1, 1) t :=
    (hasDerivAt_id t).prodMk (hasDerivAt_id t)
  exact (M.hDiagDiff a ha t ht).hasFDerivAt.comp_hasDerivAt
    (f := fun s : ℝ => (s, s)) t hPath

private lemma diag_const_hasDerivAt_zero (M : Ch2CleanOriginalModel) {a u w t c m : ℝ}
    (ha : 0 < a) (huw : u < t ∧ t < w) (hOpen : Set.Ioo u w ⊆ Set.Ioo (0 : ℝ) 1)
    (hAff : ∀ s ∈ Set.Ioo u w, M.v a (s, s) = c + m * s) :
    HasDerivAt (fun s => fderiv ℝ (M.v a) (s, s) (1, 1)) 0 t := by
  have hgConst : ∀ s ∈ Set.Ioo u w, fderiv ℝ (M.v a) (s, s) (1, 1) = m := by
    intro s hs
    have hd1 := diag_hasDerivAt_eval M ha (hOpen hs)
    have hd2 : HasDerivAt (fun r => M.v a (r, r)) m s := by
      have hLin : HasDerivAt (fun r : ℝ => c + m * r) m s := by
        simpa only [mul_one, id_eq] using ((hasDerivAt_id s).const_mul m).const_add c
      refine hLin.congr_of_eventuallyEq ?_
      filter_upwards [isOpen_Ioo.mem_nhds hs] with r hr
      exact hAff r hr
    exact hd1.unique hd2
  refine (hasDerivAt_const t m).congr_of_eventuallyEq ?_
  filter_upwards [isOpen_Ioo.mem_nhds huw] with s hs
  exact hgConst s hs

/-- **Constructive 2-Point Exceptional Set `{t₀, t_*}` on `(0, 1)`**:
without assuming any set `E` or `E.Finite`, we explicitly construct `E := {t₀, t_*}` (finite of card ≤ 2)
from MRZ v4 Thm 1.1 pointwise partition + convexity + monotonicity + `clean_zeroDiagNbhd_of_mrz_thm1_1_1`. -/
theorem clean_diag_leaf_structure_two_points (M : Ch2CleanOriginalModel) {a : ℝ} (ha : 0 < a) :
    ∃ t₀ tStar : ℝ,
      let E : Set ℝ := {t₀, tStar}
      E.Finite ∧
      ∀ t ∈ Set.Ioo (0 : ℝ) 1 \ E,
        (M.v a (t, t) = 0 ∧ HasDerivAt (fun s => fderiv ℝ (M.v a) (s, s) (1, 1)) 0 t) ∨
        (∃ α β : ℝ, 2 * α = 3 ∧ 0 ≤ α ^ 2 - β ^ 2 ∧
          HasDerivAt (fun s => fderiv ℝ (M.v a) (s, s) (1, 1)) (2 * (α + β)) t) ∨
        (∃ (c₀ : ℝ) (p : ℝ × ℝ), p ≠ (0, 0) ∧ IsSupportingAffine (M.v a) c₀ p ∧
          (t, t) ∈ affineContactSet (M.v a) c₀ p ∧ 0 < M.v a (t, t) ∧
          (∃ x₀ d : ℝ × ℝ, d ≠ (0, 0) ∧ ∀ y ∈ affineContactSet (M.v a) c₀ p, ∃ r : ℝ, y = x₀ + r • d) ∧
          (∃ b ∈ affineContactSet (M.v a) c₀ p ∩ unitBoundary, b ≠ (t, t)) ∧
          ((∀ b ∈ affineContactSet (M.v a) c₀ p ∩ unitBoundary, b.1 = b.2) →
            HasDerivAt (fun s => fderiv ℝ (M.v a) (s, s) (1, 1)) 0 t)) := by
  classical
  obtain ⟨d₀, hd₀, hZeroSeg⟩ := clean_zeroDiagNbhd_of_mrz_thm1_1_1 M ha
  let Zdiag : Set ℝ := {r ∈ Set.Ioo (0 : ℝ) 1 | M.v a (r, r) = 0}
  have hd₀Z : d₀ ∈ Zdiag := ⟨hd₀, hZeroSeg d₀ ⟨hd₀.1.le, le_rfl⟩⟩
  have hZne : Zdiag.Nonempty := ⟨d₀, hd₀Z⟩
  have hZbdd : BddAbove Zdiag := ⟨1, fun _ hr => hr.1.2.le⟩
  let t₀ : ℝ := sSup Zdiag
  have ht₀Pos : 0 < t₀ := lt_of_lt_of_le hd₀.1 (le_csSup hZbdd hd₀Z)
  have ht₀Le1 : t₀ ≤ 1 := csSup_le hZne (fun _ hr => hr.1.2.le)
  have hZeroBelow : ∀ s ∈ Set.Ioo (0 : ℝ) t₀, M.v a (s, s) = 0 := by
    intro s hs
    obtain ⟨u, huZ, hsu⟩ := exists_lt_of_lt_csSup hZne hs.2
    have hsSq : (s, s) ∈ unitClosedSquare :=
      ⟨⟨hs.1.le, (hs.2.le.trans ht₀Le1)⟩, ⟨hs.1.le, (hs.2.le.trans ht₀Le1)⟩⟩
    have huSq : (u, u) ∈ unitClosedSquare :=
      ⟨⟨huZ.1.1.le, huZ.1.2.le⟩, ⟨huZ.1.1.le, huZ.1.2.le⟩⟩
    have hLe := M.hMono a ha (s, s) (u, u) hsSq huSq hsu.le hsu.le
    linarith [huZ.2, M.hNonneg a ha (s, s) hsSq]
  have hPosAbove : ∀ s ∈ Set.Ioo t₀ 1, 0 < M.v a (s, s) := by
    intro s hs
    have hsSq : (s, s) ∈ unitClosedSquare :=
      ⟨⟨(ht₀Pos.trans hs.1).le, hs.2.le⟩, ⟨(ht₀Pos.trans hs.1).le, hs.2.le⟩⟩
    have hNe : M.v a (s, s) ≠ 0 := fun hv0 =>
      (le_csSup hZbdd ⟨⟨ht₀Pos.trans hs.1, hs.2⟩, hv0⟩).not_gt hs.1
    exact lt_of_le_of_ne (M.hNonneg a ha (s, s) hsSq) hNe.symm
  let S₁ : Set ℝ := {r ∈ Set.Ioo t₀ 1 | ∃ (c₀ : ℝ) (p : ℝ × ℝ), p ≠ (0, 0) ∧
    IsSupportingAffine (M.v a) c₀ p ∧ (r, r) ∈ affineContactSet (M.v a) c₀ p ∧
    (1, 1) ∈ affineContactSet (M.v a) c₀ p}
  let tStar : ℝ := if S₁.Nonempty then sInf S₁ else 1
  have htStarGe : t₀ ≤ tStar := by
    by_cases h : S₁.Nonempty
    · dsimp only [tStar]; rw [ite_eq_left h]; exact le_csInf h (fun _ hr => hr.1.1.le)
    · dsimp only [tStar]; rw [ite_eq_right h]; exact ht₀Le1
  have htStarLe1 : tStar ≤ 1 := by
    by_cases h : S₁.Nonempty
    · dsimp only [tStar]
      rw [ite_eq_left h]
      obtain ⟨r₁, hr₁⟩ := h
      have hBdd : BddBelow S₁ := ⟨t₀, fun _ hr => hr.1.1.le⟩
      exact (csInf_le hBdd hr₁).trans hr₁.1.2.le
    · dsimp only [tStar]; rw [ite_eq_right h]
  refine ⟨t₀, tStar, (Set.finite_singleton t₀).union (Set.finite_singleton tStar), fun t ht => ?_⟩
  have htIoo : t ∈ Set.Ioo (0 : ℝ) 1 := ht.1
  have htNe₀ : t ≠ t₀ := fun he => ht.2 (Or.inl he)
  have htNeStar : t ≠ tStar := fun he => ht.2 (Or.inr he)
  rcases lt_or_gt_of_ne htNe₀ with hLt₀ | hGt₀
  · left
    exact ⟨hZeroBelow t ⟨htIoo.1, hLt₀⟩,
      diag_const_hasDerivAt_zero M (c := 0) (m := 0) ha ⟨htIoo.1, hLt₀⟩
         (fun _ hs => ⟨hs.1, hs.2.trans_le ht₀Le1⟩)
        (fun s hs => by rw [hZeroBelow s hs]; ring)⟩
  · have htAbove : t ∈ Set.Ioo t₀ 1 := ⟨hGt₀, htIoo.2⟩
    have hvPos : 0 < M.v a (t, t) := hPosAbove t htAbove
    rcases M.hMRZ_Thm1_1_23_Diag a ha t htIoo with hv0 | hSmooth | hLeaf
    · exfalso; linarith
    · right; left; exact hSmooth
    · right; right
      rcases hLeaf with ⟨c₀, p, hpne, hsupp, hct, hvpos, hline, b, hb, hbne⟩
      refine ⟨c₀, p, hpne, hsupp, hct, hvpos, hline, ⟨b, hb, hbne⟩, fun hDiagBdry => ?_⟩
      have hbSymm := hDiagBdry b hb
      have hbSq := hb.1.1
      have h00_or_11 : b = (0, 0) ∨ b = (1, 1) := by
        have hBdry := hb.2.2
        have hNotOpen : ¬ b ∈ unitOpenSquare := fun ho => hBdry ho
        by_cases h0 : b.1 = 0
        · left; exact Prod.ext h0 (hbSymm.symm.trans h0)
        · by_cases h1 : b.1 = 1
          · right; exact Prod.ext h1 (hbSymm.symm.trans h1)
          · exfalso
            have hb1Ioo : b.1 ∈ Set.Ioo (0 : ℝ) 1 :=
              ⟨lt_of_le_of_ne hbSq.1.1 (Ne.symm h0), lt_of_le_of_ne hbSq.1.2 h1⟩
            have hb2Ioo : b.2 ∈ Set.Ioo (0 : ℝ) 1 := hbSymm ▸ hb1Ioo
            exact hNotOpen ⟨hb1Ioo, hb2Ioo⟩
      have hNot00 : b ≠ (0, 0) := by
        intro hb00
        have hc₀ : c₀ = 0 := by
          have h00mem : (0, 0) ∈ affineContactSet (M.v a) c₀ p := hb00 ▸ hb.1
          have h00v : M.v a (0, 0) = 0 := hZeroSeg 0 ⟨le_rfl, hd₀.1.le⟩
          have he := h00mem.2; linarith
        have hvHalf : M.v a (t₀ / 2, t₀ / 2) = 0 := hZeroBelow (t₀ / 2) ⟨by linarith, by linarith⟩
        have hHalfSq : (t₀ / 2, t₀ / 2) ∈ unitClosedSquare :=
          ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩
        have hSupHalf := hsupp (t₀ / 2, t₀ / 2) hHalfSq
        have hCtT := hct.2
        rw [hc₀] at hSupHalf hCtT
        have hSlopePos : 0 < p.1 + p.2 := by nlinarith [htIoo.1]
        nlinarith [ht₀Pos]
      have hb11 : b = (1, 1) := h00_or_11.resolve_left hNot00
      have htS₁ : t ∈ S₁ := ⟨htAbove, c₀, p, hpne, hsupp, hct, hb11 ▸ hb.1⟩
      have hS₁ne : S₁.Nonempty := ⟨t, htS₁⟩
      have htStarEq : tStar = sInf S₁ := ite_eq_left hS₁ne
      have htGeStar : tStar ≤ t := htStarEq ▸ csInf_le ⟨t₀, fun _ hr => hr.1.1.le⟩ htS₁
      have htGtStar : tStar < t := lt_of_le_of_ne htGeStar (Ne.symm htNeStar)
      obtain ⟨r₀, hr₀, hr₀Lt⟩ := exists_lt_of_csInf_lt hS₁ne (htStarEq ▸ htGtStar)
      rcases hr₀ with ⟨hr₀Ioo, c₁, q₁, _, hsupp₁, hct₁, h11₁⟩
      refine diag_const_hasDerivAt_zero M (c := c₁) (m := q₁.1 + q₁.2) ha ⟨hr₀Lt, htIoo.2⟩
        (fun _ hs => ⟨(ht₀Pos.trans hr₀Ioo.1).trans hs.1, hs.2⟩) (fun s hs => ?_)
      have hsSq : (s, s) ∈ unitClosedSquare :=
        ⟨⟨((ht₀Pos.trans hr₀Ioo.1).trans hs.1).le, hs.2.le⟩,
         ⟨((ht₀Pos.trans hr₀Ioo.1).trans hs.1).le, hs.2.le⟩⟩
      have hLow : c₁ + (q₁.1 + q₁.2) * s ≤ M.v a (s, s) := by
        simpa [add_mul, add_assoc] using hsupp₁ (s, s) hsSq
      have h1r₀ : 0 < 1 - r₀ := sub_pos.mpr hr₀Ioo.2
      let α : ℝ := (1 - s) / (1 - r₀)
      let β : ℝ := (s - r₀) / (1 - r₀)
      have hα0 : 0 ≤ α := div_nonneg (sub_nonneg.mpr hs.2.le) h1r₀.le
      have hβ0 : 0 ≤ β := div_nonneg (sub_nonneg.mpr hs.1.le) h1r₀.le
      have hαβ : α + β = 1 := by dsimp [α, β]; field_simp [h1r₀.ne']; ring
      have hr₀Sq : (r₀, r₀) ∈ unitClosedSquare := hct₁.1
      have h11Sq : ((1 : ℝ), (1 : ℝ)) ∈ unitClosedSquare := ⟨⟨zero_le_one, le_rfl⟩, ⟨zero_le_one, le_rfl⟩⟩
      have hHigh := (M.hConv a ha).2 hr₀Sq h11Sq hα0 hβ0 hαβ
      have hPt : α • (r₀, r₀) + β • ((1 : ℝ), (1 : ℝ)) = (s, s) := by
        ext <;> simp [α, β, smul_eq_mul] <;> field_simp [h1r₀.ne'] <;> ring
      rw [hPt, hct₁.2, h11₁.2] at hHigh
      have hEqUpp : α * (c₁ + q₁.1 * r₀ + q₁.2 * r₀) + β * (c₁ + q₁.1 * 1 + q₁.2 * 1) =
          c₁ + (q₁.1 + q₁.2) * s := by
        dsimp [α, β]; field_simp [h1r₀.ne']; ring
      rw [smul_eq_mul, smul_eq_mul, hEqUpp] at hHigh
      exact le_antisymm hHigh hLow

/-- Package `M : Ch2CleanOriginalModel` into the canonical `Ch2OriginalModel` (every removed field derived cleanly). -/
noncomputable def Ch2CleanOriginalModel.toCh2OriginalModel (M : Ch2CleanOriginalModel) :
    Ch2OriginalModel where
  v := M.v
  hNonneg := M.hNonneg
  hConv := M.hConv
  hSymm := fun _ ha => clean_symm_of_unique_minimizer M ha
  hMono := M.hMono
  hCont := M.hCont
  hLip := M.hLip
  hRCMinimizer := M.hRCMinimizer
  hRCMinimizerUnique := M.hRCMinimizerUnique
  hRademacher := M.hRademacher
  hRCIntegrable := M.hRCIntegrable
  hZeroGradRigidity := M.hZeroGradRigidity
  hIBP_MaxPerturb := M.hIBP_MaxPerturb
  hIBP_InnerProfile := M.hIBP_InnerProfile
  hIBP_CornerQuadratic := M.hIBP_CornerQuadratic
  hZeroDiagNbhd := fun _ ha => clean_zeroDiagNbhd_of_mrz_thm1_1_1 M ha
  hNoPaid2DFace := M.hNoPaid2DFace
  hDiagDiff := M.hDiagDiff
  hMRZ_Eq1_SWCut := M.hMRZ_Eq1_SWCut
  hMRZ_Eq1_CornerCut := M.hMRZ_Eq1_CornerCut
  hMRZ_DiagLeafStructure := fun a ha =>
    ⟨M.hDiagGradCont a ha, let ⟨t₀, tStar, hEf, hStr⟩ := clean_diag_leaf_structure_two_points M ha
      ⟨{t₀, tStar}, hEf, hStr⟩⟩

/-- **Derived `hDiagSecondDerivBound` with Constructed Two-Point Set `{t₀, t_*}`**:
directly proves `fderiv (v_a) (t, t) (1, 1) - fderiv (v_a) (s, s) (1, 1) ≤ 6(t - s)` under
`¬ HasPaidTwoEndedChord (M.v a)` with zero `E.Finite` hypothesis. -/
theorem clean_diagSecondDerivBound (M : Ch2CleanOriginalModel) {a : ℝ} (ha : 0 < a)
    (hno : ¬ HasPaidTwoEndedChord (M.v a)) {s t : ℝ} (hs0 : 0 < s) (hst : s ≤ t) (ht1 : t < 1) :
    fderiv ℝ (M.v a) (t, t) (1, 1) - fderiv ℝ (M.v a) (s, s) (1, 1) ≤ 6 * (t - s) :=
  derived_diagSecondDerivBound M.toCh2OriginalModel ha hno hs0 hst ht1

/-- **Unique Critical Threshold Theorem from `Ch2CleanOriginalModel`**
(no `hSymm`, no `hZeroDiagNbhd`, no `hMRZ_DiagLeafStructure`, and no `E.Finite` assumed). -/
theorem unique_critical_threshold_of_clean_mrz (M : Ch2CleanOriginalModel) :
    let SStar := sSup (paidSWChordSums M.v)
    let aStar := kappa SStar
    0 < SStar ∧ SStar < Real.sqrt (2 / 3) ∧
    (2949 / 100000 : ℝ) < aStar ∧ aStar < 2 ∧
    paidChordParams M.v = Set.Ioi aStar ∧
    (∀ a' : ℝ, paidChordParams M.v = Set.Ioi a' → a' = aStar) ∧
    (∀ a ∈ Set.Ioc (0 : ℝ) aStar, ¬ HasPaidTwoEndedChord (M.v a)) ∧
    {y ∈ unitClosedSquare | M.v aStar y = 0} = swTriangle SStar :=
  unique_critical_threshold_of_rochet_chone M.toCh2OriginalModel

end F06FormalEconLab.Ch2
