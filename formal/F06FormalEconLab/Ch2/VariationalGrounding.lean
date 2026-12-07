import F06FormalEconLab.Ch2.RochetChoneVariational
import F06FormalEconLab.Foundations.M1ThresholdAndWelfare

namespace F06FormalEconLab.Ch2
open MeasureTheory

/-- Concrete 2D Bregman identities for `rcEnergyOn D a`: forward Bregman, reverse Bregman,
and nonnegativity of `dirichletDiffOn D u φ`. -/
theorem rcEnergyOn_bregman_identities
    {D : Set (ℝ × ℝ)} {a : ℝ} {u φ : ℝ × ℝ → ℝ}
    (hint : RCIntegrablePair D a u φ) :
    0 ≤ dirichletDiffOn D u φ ∧
    rcEnergyOn D a φ - rcEnergyOn D a u =
      (rcFirstVarOn D a u φ - rcFirstVarOn D a u u) + (1 / 2) * dirichletDiffOn D u φ ∧
    rcEnergyOn D a φ - rcEnergyOn D a u =
      (rcFirstVarOn D a φ φ - rcFirstVarOn D a φ u) - (1 / 2) * dirichletDiffOn D u φ := by
  rcases hint with ⟨hu, hv, huv, huu, hvv, hvu, hd⟩
  refine ⟨integral_nonneg (fun y => add_nonneg (sq_nonneg _) (sq_nonneg _)), ?_, ?_⟩
  · unfold rcEnergyOn rcFirstVarOn dirichletDiffOn
    rw [← integral_sub hv hu, ← integral_sub huv huu, ← integral_const_mul,
      ← integral_add (f := fun y => rcFirstVarIntegrand a u φ y - rcFirstVarIntegrand a u u y)
        (g := fun y => (1 / 2) * sqDist2D (grad2D φ y) (grad2D u y))
        (huv.sub huu) (hd.const_mul (1 / 2 : ℝ))]
    congr 1
    funext y
    unfold rcIntegrand rcFirstVarIntegrand sqDist2D
    ring
  · unfold rcEnergyOn rcFirstVarOn dirichletDiffOn
    rw [← integral_sub hv hu, ← integral_sub hvv hvu, ← integral_const_mul,
      ← integral_sub (f := fun y => rcFirstVarIntegrand a φ φ y - rcFirstVarIntegrand a φ u y)
        (g := fun y => (1 / 2) * sqDist2D (grad2D φ y) (grad2D u y))
        (hvv.sub hvu) (hd.const_mul (1 / 2 : ℝ))]
    congr 1
    funext y
    unfold rcIntegrand rcFirstVarIntegrand sqDist2D
    ring

/-- Measure-theoretic geometry on `Q = (0, 1)²` for any `S ∈ (0, 1)`:
`volume (swChord S) = 0`, `volume (swOpenTriangle S) = ENNReal.ofReal (S^2 / 2)`,
`chordIntegral S (fun _ => 1) = √2 * S`, and `rochetChoneJ` splits additively across `T_S` and `E_S`. -/
theorem volume_swChord_zero_and_triangle_area
    {S : ℝ} (hS0 : 0 < S) (hS1 : S < 1) :
    volume (swChord S) = 0 ∧
    volume (swOpenTriangle S) = ENNReal.ofReal (S ^ 2 / 2) ∧
    chordIntegral S (fun _ => 1) = Real.sqrt 2 * S ∧
    (∀ (a : ℝ) (φ : ℝ × ℝ → ℝ),
      IntegrableOn (rcIntegrand a φ) unitOpenSquare volume →
      rochetChoneJ a φ = rcEnergyOn (swOpenTriangle S) a φ + rcEnergyOn (swOpenExterior S) a φ) := by
  have hsum : Continuous coordSum := continuous_fst.add continuous_snd
  have hQ : IsOpen unitOpenSquare := isOpen_Ioo.prod isOpen_Ioo
  have hT : IsOpen (swOpenTriangle S) := hQ.inter (isOpen_lt hsum continuous_const)
  have hE : IsOpen (swOpenExterior S) := hQ.inter (isOpen_lt continuous_const hsum)
  have hline : volume {y : ℝ × ℝ | coordSum y = S} = 0 := by
    change (volume.prod volume) {y : ℝ × ℝ | coordSum y = S} = 0
    rw [Measure.prod_apply (isClosed_eq hsum continuous_const).measurableSet]
    have hs (x : ℝ) : Prod.mk x ⁻¹' {y : ℝ × ℝ | coordSum y = S} = {S - x} := by
      ext z
      change (x + z = S) ↔ z = S - x
      constructor <;> intro hz <;> linarith
    simp only [hs, measure_singleton, lintegral_zero]
  have hc : volume (swChord S) = 0 :=
    measure_mono_null (fun _ hy => hy.2) hline
  refine ⟨hc, ?_, by simp [chordIntegral], ?_⟩
  · change (volume.prod volume) (swOpenTriangle S) = _
    rw [Measure.prod_apply hT.measurableSet]
    have hs (x : ℝ) : volume (Prod.mk x ⁻¹' swOpenTriangle S) =
        (Set.Ioo 0 S).indicator (fun x => ENNReal.ofReal (S - x)) x := by
      by_cases hx : x ∈ Set.Ioo (0 : ℝ) S
      · rw [Set.indicator_of_mem hx]
        have he : Prod.mk x ⁻¹' swOpenTriangle S = Set.Ioo 0 (S - x) := by
          ext z
          change ((0 < x ∧ x < 1) ∧ (0 < z ∧ z < 1)) ∧ x + z < S ↔ 0 < z ∧ z < S - x
          constructor
          · rintro ⟨⟨_, hz⟩, hc⟩
            exact ⟨hz.1, by linarith⟩
          · intro hz
            exact ⟨⟨⟨hx.1, hx.2.trans hS1⟩, ⟨hz.1, by linarith [hx.1, hz.2]⟩⟩,
              by linarith [hz.2]⟩
        rw [he, Real.volume_Ioo, sub_zero]
      · rw [Set.indicator_of_notMem hx]
        have he : Prod.mk x ⁻¹' swOpenTriangle S = ∅ := by
          apply Set.eq_empty_iff_forall_notMem.mpr
          intro z hz
          change ((0 < x ∧ x < 1) ∧ (0 < z ∧ z < 1)) ∧ x + z < S at hz
          exact hx ⟨hz.1.1.1, by linarith [hz.1.2.1, hz.2]⟩
        simp [he]
    simp only [hs]
    rw [lintegral_indicator measurableSet_Ioo]
    have hi : IntegrableOn (fun x : ℝ => S - x) (Set.Ioo 0 S) :=
      (continuous_const.sub continuous_id).continuousOn.integrableOn_Icc.mono_set Set.Ioo_subset_Icc_self
    rw [← ofReal_integral_eq_lintegral_ofReal hi]
    · congr 1
      rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le hS0.le]
      have hd (x : ℝ) : HasDerivAt (fun t : ℝ => S * t - t ^ 2 / 2) (S - x) x := by
        convert ((hasDerivAt_id x).const_mul S).sub ((hasDerivAt_id x).pow 2 |>.div_const 2) using 1
        · rfl
        · simp [id_eq]
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ => hd x)
        ((continuous_const (y := S)).sub continuous_id |>.intervalIntegrable 0 S)]
      ring
    · filter_upwards [ae_restrict_mem measurableSet_Ioo] with x hx
      exact sub_nonneg.mpr hx.2.le
  · intro a φ hφ
    have hu : swOpenTriangle S ∪ swOpenExterior S ⊆ unitOpenSquare :=
      Set.union_subset (fun _ hy => hy.1) (fun _ hy => hy.1)
    have hae : unitOpenSquare =ᵐ[volume] swOpenTriangle S ∪ swOpenExterior S := by
      have hne : ∀ᵐ y ∂(volume : Measure (ℝ × ℝ)), coordSum y ≠ S :=
        ae_iff.mpr (by simpa only [not_not] using hline)
      filter_upwards [hne] with y hy
      exact ⟨fun h => (lt_or_gt_of_ne hy).elim
        (fun ht => Or.inl ⟨h, ht⟩) (fun ht => Or.inr ⟨h, ht⟩), fun h => hu h⟩
    have hd : Disjoint (swOpenTriangle S) (swOpenExterior S) :=
      Set.disjoint_left.mpr (fun _ ht he => (lt_asymm ht.2 he.2))
    unfold rochetChoneJ rcEnergyOn
    rw [setIntegral_congr_set hae]
    exact setIntegral_union hd hE.measurableSet
      (hφ.mono_set (fun _ hy => hy.1)) (hφ.mono_set (fun _ hy => hy.1))

/-- Analytic ODE & cut-flux invariance for the 1D inner profile `h_b(s)` on `exclCutoff b < s`. -/
theorem innerProfile_pde_and_cutFlux_invariance
    {b s S : ℝ} (hb : 0 ≤ b) (hs : exclCutoff b < s) (hS : exclCutoff b < S) :
    HasDerivAt (innerProfile b) (innerProfileDeriv b s) s ∧
    HasDerivAt (fun t : ℝ => innerProfileDeriv b t) ((3 / 4) + 1 / (2 * s ^ 2)) s ∧
    (3 : ℝ) - 2 * ((3 / 4) + 1 / (2 * s ^ 2)) = -2 * (b - innerProfileDeriv b s) / s ∧
    rcCutFlux b S (innerProfileDeriv b S) = (-2 * kappa S - S) / Real.sqrt 2 := by
  have h := innerProfile_hasDerivAt_and_convex hb
  have hs0 := (exclCutoff_spec_and_kappa_inv hb).1.trans hs
  refine ⟨h.1 s, ?_, ?_, ?_⟩
  · have hi := hasDerivAt_id s
    have hd := ((hi.const_mul (3 / 4 : ℝ)).const_add b).sub
      ((hi.const_mul (2 : ℝ)).inv (by simpa using hs0.ne'))
    have hd' : HasDerivAt (fun t : ℝ => b + (3 / 4) * t - (2 * t)⁻¹)
        ((3 / 4) + 1 / (2 * s ^ 2)) s := by
      convert hd using 1
      · funext t
        rfl
      · simp only [id_eq, mul_one]
        field_simp
        ring
    apply hd'.congr_of_eventuallyEq
    filter_upwards [Ioi_mem_nhds hs] with t ht
    have ht' : exclCutoff b < t := ht
    simp [innerProfileDeriv, ht'.not_ge, one_div]
  · rw [h.2.2.2.2 s hs]
    ring
  · rw [rcCutFlux, innerProfileDeriv, ite_eq_right hS.not_ge, kappa]
    congr 1
    ring

/-- Analytic PDE identity `Δq = 3` and actual zero outward normal residual evaluation on both
incident fixed edges for `cornerQuadratic a c` at `c = (0, 1)` (west & north),
`c = (1, 0)` (south & east), and `c = (1, 1)` (east & north). -/
theorem cornerQuadratic_pde_and_edge_flux
    (a : ℝ) (c : ℝ × ℝ) :
    (∀ y : ℝ × ℝ,
      HasFDerivAt (cornerQuadratic a c)
        ((((3 / 2) * (y.1 - c.1) + a + c.1) • ContinuousLinearMap.fst ℝ ℝ ℝ) +
         (((3 / 2) * (y.2 - c.2) + a + c.2) • ContinuousLinearMap.snd ℝ ℝ ℝ)) y) ∧
    (∀ y : ℝ × ℝ,
      grad2D (cornerQuadratic a c) y = ((3 / 2) * (y.1 - c.1) + a + c.1, (3 / 2) * (y.2 - c.2) + a + c.2) ∧
      HasDerivAt (fun t => (3 / 2) * (t - c.1) + a + c.1) (3 / 2) y.1 ∧
      HasDerivAt (fun t => (3 / 2) * (t - c.2) + a + c.2) (3 / 2) y.2) ∧
    (∀ y₂ : ℝ, a - (grad2D (cornerQuadratic a (0, 1)) (0, y₂)).1 = 0) ∧
    (∀ y₁ : ℝ, (grad2D (cornerQuadratic a (0, 1)) (y₁, 1)).2 - (a + 1) = 0) ∧
    (∀ y₁ : ℝ, a - (grad2D (cornerQuadratic a (1, 0)) (y₁, 0)).2 = 0) ∧
    (∀ y₂ : ℝ, (grad2D (cornerQuadratic a (1, 0)) (1, y₂)).1 - (a + 1) = 0) ∧
    (∀ y₂ : ℝ, (grad2D (cornerQuadratic a (1, 1)) (1, y₂)).1 - (a + 1) = 0) ∧
    (∀ y₁ : ℝ, (grad2D (cornerQuadratic a (1, 1)) (y₁, 1)).2 - (a + 1) = 0) := by
  have hd (a : ℝ) (c y : ℝ × ℝ) :
      HasFDerivAt (cornerQuadratic a c)
        (((3 / 2 * (y.1 - c.1) + a + c.1) • ContinuousLinearMap.fst ℝ ℝ ℝ) +
          ((3 / 2 * (y.2 - c.2) + a + c.2) • ContinuousLinearMap.snd ℝ ℝ ℝ)) y := by
    have h₁ := (ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt (x := y) |>.sub_const c.1
    have h₂ := (ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt (x := y) |>.sub_const c.2
    unfold cornerQuadratic
    convert (((h₁.pow 2).const_mul (3 / 4 : ℝ)).add
      ((h₂.pow 2).const_mul (3 / 4 : ℝ))).add
      ((h₁.const_mul (a + c.1)).add (h₂.const_mul (a + c.2))) using 1 <;>
      first | (apply ContinuousLinearMap.ext; intro z; simp; ring) | (funext z; simp; ring)
  have hg (a : ℝ) (c y : ℝ × ℝ) :
      grad2D (cornerQuadratic a c) y =
        ((3 / 2) * (y.1 - c.1) + a + c.1, (3 / 2) * (y.2 - c.2) + a + c.2) := by
    rw [grad2D, (hd a c y).fderiv]
    simp
  have hl (d t : ℝ) : HasDerivAt (fun x => (3 / 2 : ℝ) * (x - d) + a + d) (3 / 2) t := by
    simpa using ((((hasDerivAt_id t).sub_const d).const_mul (3 / 2 : ℝ)).add_const a).add_const d
  exact ⟨hd a c, fun y => ⟨hg a c y, hl c.1 y.1, hl c.2 y.2⟩,
    by intro; norm_num [hg], by intro; norm_num [hg], by intro; norm_num [hg],
    by intro; norm_num [hg], by intro; norm_num [hg], by intro; norm_num [hg]⟩

private theorem square_convex : Convex ℝ unitClosedSquare :=
  (convex_Icc _ _).prod (convex_Icc _ _)

private theorem open_square_open : IsOpen unitOpenSquare :=
  isOpen_Ioo.prod isOpen_Ioo

private theorem open_square_convex : Convex ℝ unitOpenSquare :=
  (convex_Ioo _ _).prod (convex_Ioo _ _)

private theorem square_closure : closure unitOpenSquare = unitClosedSquare := by
  rw [unitOpenSquare, closure_prod_eq, closure_Ioo zero_ne_one, unitClosedSquare]

private theorem square_lip_max {f g : ℝ × ℝ → ℝ}
    (hf : IsLipschitzOnSquare f) (hg : IsLipschitzOnSquare g) :
    IsLipschitzOnSquare (fun y => max (f y) (g y)) := by
  obtain ⟨A, hA, hf⟩ := hf
  obtain ⟨B, hB, hg⟩ := hg
  refine ⟨max A B, hA.trans (le_max_left _ _), fun x hx y hy => ?_⟩
  apply (abs_max_sub_max_le_max (f x) (g x) (f y) (g y)).trans
  exact max_le ( (hf x hx y hy).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity)))
    ((hg x hx y hy).trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity)))

private theorem square_lip_of_fderiv {f g₁ g₂ : ℝ × ℝ → ℝ}
    (h₁ : ContinuousOn g₁ unitClosedSquare) (h₂ : ContinuousOn g₂ unitClosedSquare)
    (hd : ∀ y ∈ unitClosedSquare, HasFDerivAt f
      (g₁ y • ContinuousLinearMap.fst ℝ ℝ ℝ + g₂ y • ContinuousLinearMap.snd ℝ ℝ ℝ) y) :
    IsLipschitzOnSquare f := by
  have hc : IsCompact unitClosedSquare := isCompact_Icc.prod isCompact_Icc
  obtain ⟨A, hA⟩ := (hc.image_of_continuousOn (h₁.norm)).bddAbove
  obtain ⟨B, hB⟩ := (hc.image_of_continuousOn (h₂.norm)).bddAbove
  let L := max A 0 * ‖ContinuousLinearMap.fst ℝ ℝ ℝ‖ +
    max B 0 * ‖ContinuousLinearMap.snd ℝ ℝ ℝ‖
  have hL : 0 ≤ L := add_nonneg
    (mul_nonneg (le_max_right _ _) (norm_nonneg _))
    (mul_nonneg (le_max_right _ _) (norm_nonneg _))
  refine ⟨L, hL, fun x hx y hy => ?_⟩
  have ht := square_convex.norm_image_sub_le_of_norm_hasFDerivWithin_le (C := L)
    (fun z hz => (hd z hz).hasFDerivWithinAt) (fun z hz => ?_) hy hx
  · rw [Real.norm_eq_abs] at ht
    exact ht.trans (mul_le_mul_of_nonneg_left
      (by rw [Prod.norm_def, Prod.fst_sub, Prod.snd_sub, Real.norm_eq_abs, Real.norm_eq_abs]
          exact max_le (le_add_of_nonneg_right (abs_nonneg _)) (le_add_of_nonneg_left (abs_nonneg _))) hL)
  · apply (norm_add_le _ _).trans
    rw [norm_smul, norm_smul]
    exact add_le_add
      (mul_le_mul_of_nonneg_right ((hA ⟨z, hz, rfl⟩).trans (le_max_left _ _)) (norm_nonneg _))
      (mul_le_mul_of_nonneg_right ((hB ⟨z, hz, rfl⟩).trans (le_max_left _ _)) (norm_nonneg _))

private theorem perturb_comparison (M : Ch2OriginalModel) {a : ℝ} (ha : 0 < a)
    {P : ℝ × ℝ → ℝ} (hc : ConvexOn ℝ unitClosedSquare P)
    (ht : ContinuousOn P unitClosedSquare) (hl : IsLipschitzOnSquare P)
    {z : ℝ × ℝ} (hz : z ∈ unitClosedSquare) (hPz : P z ≤ M.v a z) :
    let f := fun y => max (M.v a y) (P y)
    let B := rcFirstVarOn unitOpenSquare a f f - rcFirstVarOn unitOpenSquare a f (M.v a)
    0 ≤ dirichletDiffOn unitOpenSquare (M.v a) f ∧
    rochetChoneJ a f - rochetChoneJ a (M.v a) =
      B - (1 / 2) * dirichletDiffOn unitOpenSquare (M.v a) f ∧
    (B ≤ 0 → ∀ y ∈ unitClosedSquare, P y ≤ M.v a y) := by
  dsimp only
  let f := fun y => max (M.v a y) (P y)
  have fc : ConvexOn ℝ unitClosedSquare f := (M.hConv a ha).sup hc
  have ft : ContinuousOn f unitClosedSquare := fun y hy => (M.hCont a ha y hy).max (ht y hy)
  have fl : IsLipschitzOnSquare f := square_lip_max (M.hLip a ha) hl
  have hi := M.hRCIntegrable unitOpenSquare (Set.Subset.rfl) open_square_open.measurableSet
    a ha.le _ f (M.hConv a ha) (M.hCont a ha) (M.hLip a ha) fc ft fl
  obtain ⟨hD, _, he⟩ := rcEnergyOn_bregman_identities hi
  refine ⟨hD, he, fun hb => ?_⟩
  have hm := M.hRCMinimizer a ha f fc ft fl
    (fun y hy => (M.hNonneg a ha y hy).trans (le_max_left _ _))
  change rochetChoneJ a f - rochetChoneJ a (M.v a) =
    _ - (1 / 2) * dirichletDiffOn unitOpenSquare (M.v a) f at he
  have hd : dirichletDiffOn unitOpenSquare (M.v a) f = 0 := by linarith
  obtain ⟨k, hk⟩ := M.hZeroGradRigidity unitOpenSquare open_square_open
    open_square_convex.isPreconnected (Set.Subset.rfl) _ f (M.hLip a ha) fl hd
  rw [square_closure] at hk
  have hkz := hk z hz
  change max (M.v a z) (P z) = M.v a z + k at hkz
  rw [max_eq_left hPz] at hkz
  intro y hy
  have hky := hk y hy
  change max (M.v a y) (P y) = M.v a y + k at hky
  linarith [le_max_right (M.v a y) (P y)]

/-- Derives BOTH `|T_S| - k |C_S| = 1` AND `p ≤ a` (`hCutMassBalance`) directly from `Ch2OriginalModel`
using `hMRZ_Eq1_SWCut` (`1`-test), `volume_swChord_zero_and_triangle_area`, and `westPerturb` comparison
via `hIBP_MaxPerturb` and `hRCMinimizer`. -/
theorem swChord_cutMassBalance_and_slope_le_a
    (M : Ch2OriginalModel) {a S h p : ℝ}
    (ha : 0 < a) (hc : HasPaidSWChordAt (M.v a) S)
    (hp : 0 < p) (hsupp : IsSupportingAffine (M.v a) h (p, p))
    (hcontact : affineContactSet (M.v a) h (p, p) = swChord S) :
    (S ^ 2 / 2) - ((2 * p - 2 * a - S) / Real.sqrt 2) * (Real.sqrt 2 * S) = 1 ∧
    p ≤ a := by
  have hS0 := hc.1.1
  have hS1 := hc.1.2
  obtain ⟨_, harea, hlen, _⟩ := volume_swChord_zero_and_triangle_area hS0 hS1
  have htest := (M.hMRZ_Eq1_SWCut a S ha hc h p hp hsupp hcontact).1
  have hconst : rcFirstVarOn (swOpenTriangle S) a (M.v a) (fun _ => 1) = S ^ 2 / 2 := by
    simp [rcFirstVarOn, rcFirstVarIntegrand, grad2D, measureReal_def, harea,
      ENNReal.toReal_ofReal (show 0 ≤ S ^ 2 / 2 by positivity)]
  refine ⟨by simpa [rcCutFirstVar, rcCutFlux, hconst, hlen] using htest, ?_⟩
  by_contra! hpa
  let K := (Set.Icc (0 : ℝ) (S / 2) ×ˢ ({0} : Set ℝ)) ∪
    (Set.Icc (0 : ℝ) 1 ×ˢ ({1} : Set ℝ))
  let d : ℝ × ℝ → ℝ := fun y => M.v a y - (h + p * (y.1 + y.2))
  have hK : K ⊆ unitClosedSquare := by
    rintro ⟨x, y⟩ (⟨hx, hy⟩ | ⟨hx, hy⟩)
    · have hy' : y = 0 := hy
      subst y
      exact ⟨⟨hx.1, by linarith [hx.2]⟩, ⟨le_rfl, zero_le_one⟩⟩
    · have hy' : y = 1 := hy
      subst y
      exact ⟨hx, ⟨zero_le_one, le_rfl⟩⟩
  have hgap : ∀ y ∈ K, 0 < d y := by
    intro y hy
    have hsq := hK hy
    have hle := hsupp y hsq
    by_contra! hnot
    have heq : y ∈ affineContactSet (M.v a) h (p, p) := by
      refine ⟨hsq, ?_⟩
      dsimp [d] at hnot
      change h + p * y.1 + p * y.2 ≤ M.v a y at hle
      change M.v a y = h + p * y.1 + p * y.2
      linarith
    rw [hcontact] at heq
    have hs : y.1 + y.2 = S := heq.2
    rcases hy with ⟨hx, hy⟩ | ⟨hx, hy⟩
    · change y.2 = 0 at hy
      linarith [hx.2]
    · change y.2 = 1 at hy
      linarith [hx.1]
  have hKc : IsCompact K :=
    (isCompact_Icc.prod isCompact_singleton).union (isCompact_Icc.prod isCompact_singleton)
  have hKn : K.Nonempty := ⟨(0, 1), Or.inr ⟨⟨le_rfl, zero_le_one⟩, rfl⟩⟩
  have hdc : ContinuousOn d K := ((M.hCont a ha).mono hK).sub (by fun_prop)
  obtain ⟨z, hzK, hzmin⟩ := hKc.exists_isMinOn hKn hdc
  let ε := min (S / 4) (min ((p - a) / 6) (d z / 3))
  have hε : 0 < ε := lt_min (by positivity)
    (lt_min (by linarith) (by linarith [hgap z hzK]))
  have hεS : ε ≤ S / 4 := min_le_left _ _
  have hε₁ : ε ≤ 1 := by linarith
  have hεp : ε ≤ (p - a) / 6 := (min_le_right _ _).trans (min_le_left _ _)
  have hεd : ε ≤ d z / 3 := (min_le_right _ _).trans (min_le_right _ _)
  have hsmall : (3 / 2) * ε ^ 2 < d z := by
    nlinarith [mul_nonneg hε.le (sub_nonneg.mpr hε₁), hgap z hzK]
  let P := westPerturb h p ε
  let g : ℝ × ℝ → ℝ := fun y => p - 3 * max (ε - y.1) 0
  have hg : Continuous g := by unfold g; fun_prop
  have ht : Continuous P := by unfold P westPerturb; fun_prop
  let A : ℝ := 2 - 3 * ε
  have hA0 : 0 ≤ A := by dsimp [A]; linarith
  have hA2 : A ≤ 2 := by dsimp [A]; linarith
  have hA : (2 - A) / 3 = ε := by dsimp [A]; ring
  have hd := (smallBarrierH_convex_deriv_and_flux hA0 hA2).2.2.2.1
  rw [hA] at hd
  have hdf (x : ℝ) : HasDerivAt (fun t : ℝ => (3 / 2) * max (ε - t) 0 ^ 2)
      (-(3 * max (ε - x) 0)) x := by
    have hi : HasDerivAt (fun t : ℝ => 2 * ε - t) (-1) x := by
      simpa using (hasDerivAt_id x).const_sub (2 * ε)
    convert (hd (2 * ε - x)).comp x hi using 1
    · funext t
      simp only [Function.comp_apply]
      rw [show 2 * ε - t - ε = ε - t by ring]
    · rw [show 2 * ε - x - ε = ε - x by ring]
      ring
  have hf (y : ℝ × ℝ) : HasFDerivAt P
      (g y • ContinuousLinearMap.fst ℝ ℝ ℝ + p • ContinuousLinearMap.snd ℝ ℝ ℝ) y := by
    have hs := ((ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt (x := y)).add
      ((ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt (x := y))
    convert ((hs.const_mul p).const_add h).add
      ((hdf y.1).comp_hasFDerivAt y (ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt) using 1
    · rfl
    · apply ContinuousLinearMap.ext
      intro w
      simp [g]
      ring
  have hca : ConvexOn ℝ unitClosedSquare (fun y : ℝ × ℝ => ε - y.1) := by
    convert (convexOn_const ε square_convex).add
      ((-LinearMap.fst ℝ ℝ ℝ).convexOn square_convex) using 1
    ext y
    simp [sub_eq_add_neg]
  have hmax := hca.sup (convexOn_const 0 square_convex)
  have hh := (hmax.pow (fun _ _ => le_max_right _ _) 2).smul (by norm_num : (0 : ℝ) ≤ 3 / 2)
  have hlin := (convexOn_const h square_convex).add
    ((p • (LinearMap.fst ℝ ℝ ℝ + LinearMap.snd ℝ ℝ ℝ)).convexOn square_convex)
  have hcv : ConvexOn ℝ unitClosedSquare P := hlin.add hh
  have hL := square_lip_of_fderiv hg.continuousOn continuousOn_const (fun y _ => hf y)
  have hle (y : ℝ × ℝ) (hy : y ∈ unitClosedSquare) (hcase : ε ≤ y.1 ∨ y ∈ K) : P y ≤ M.v a y := by
    have hs := hsupp y hy
    change h + p * y.1 + p * y.2 ≤ M.v a y at hs
    rcases hcase with hh | hh
    · simp [P, westPerturb, max_eq_right (sub_nonpos.mpr hh)]
      linarith
    · have hbound : max (ε - y.1) 0 ≤ ε := max_le (by linarith [hy.1.1]) hε.le
      have hn : 0 ≤ max (ε - y.1) 0 := le_max_right _ _
      have hdle : d z ≤ d y := hzmin hh
      dsimp [d] at hdle
      dsimp [P, westPerturb]
      nlinarith [mul_nonneg (sub_nonneg.mpr hbound) (add_nonneg hε.le hn)]
  have hb := M.hIBP_MaxPerturb a P g (fun _ => p) ha hcv ht.continuousOn hL
    hg.continuousOn continuousOn_const (fun y hy hlt => ?_)
  · have hz := hle z (hK hzK) (Or.inr hzK)
    obtain ⟨_, _, hcompare⟩ := perturb_comparison M ha hcv ht.continuousOn hL (hK hzK) hz
    dsimp only at hb hcompare
    have hi (f : ℝ → ℝ × ℝ) (w : ℝ × ℝ → ℝ)
        (hs : ∀ t ∈ Set.Icc (0 : ℝ) 1, w (f t) ≤ 0 ∨ P (f t) ≤ M.v a (f t)) :
        (∫ t in (0 : ℝ)..1, w (f t) * max (P (f t) - M.v a (f t)) 0) ≤ 0 := by
      rw [← neg_nonneg, ← intervalIntegral.integral_neg]
      apply intervalIntegral.integral_nonneg zero_le_one
      intro t ht'
      rcases hs t ht' with h | h
      · exact neg_nonneg.mpr (mul_nonpos_of_nonpos_of_nonneg h (le_max_right _ _))
      · simp [max_eq_right (sub_nonpos.mpr h)]
    have he := hi (fun t => (1, t)) (fun y => g y - (a + 1))
      (fun _ hx => Or.inr (hle _ ⟨⟨zero_le_one, le_rfl⟩, hx⟩ (Or.inl hε₁)))
    have hw := hi (fun t => (0, t)) (fun y => a - g y)
      (fun _ _ => Or.inl (by simp [g, max_eq_left hε.le]; linarith))
    have hn := hi (fun t => (t, 1)) (fun _ => p - (a + 1))
      (fun _ hx => Or.inr (hle _ ⟨hx, ⟨zero_le_one, le_rfl⟩⟩ (Or.inr (Or.inr ⟨hx, rfl⟩))))
    have hs := hi (fun t => (t, 0)) (fun _ => a - p) (fun _ _ => Or.inl (by linarith))
    have hy : (0, S) ∈ unitClosedSquare := ⟨⟨le_rfl, zero_le_one⟩, ⟨hS0.le, hS1.le⟩⟩
    have hyc : (0, S) ∈ affineContactSet (M.v a) h (p, p) := by
      rw [hcontact]
      exact ⟨hy, by simp [coordSum]⟩
    have H := hcompare (by linarith) (0, S) hy
    have heq := hyc.2
    change M.v a (0, S) = h + p * 0 + p * S at heq
    simp [P, westPerturb, max_eq_left hε.le, heq] at H
    nlinarith [sq_pos_of_pos hε]
  · have hyc : y ∈ unitClosedSquare :=
      ⟨⟨hy.1.1.le, hy.1.2.le⟩, ⟨hy.2.1.le, hy.2.2.le⟩⟩
    have hlt' : y.1 < ε := lt_of_not_ge
      (fun he => (not_lt_of_ge (hle y hyc (Or.inl he))) hlt)
    refine ⟨hf y, 3, 0, ?_, hasDerivAt_const _ _, by norm_num⟩
    have hdlin : HasDerivAt (fun t : ℝ => p - 3 * (ε - t)) 3 y.1 := by
      simpa using (((hasDerivAt_id y.1).const_sub ε).const_mul (3 : ℝ)).const_sub p
    apply hdlin.congr_of_eventuallyEq
    filter_upwards [Iio_mem_nhds hlt'] with t ht'
    simp [g, max_eq_left (sub_nonneg.mpr (show t < ε from ht').le)]

private theorem affine_cut_geometry (l : ℝ × ℝ → ℝ)
    (hl : Continuous l)
    (hm : ∀ (x y : ℝ × ℝ) (r t : ℝ), r + t = 1 → l (r • x + t • y) = r * l x + t * l y)
    {c : ℝ × ℝ} (hc : c ∈ unitClosedSquare) (hcl : 0 < l c) :
    let D := {y ∈ unitOpenSquare | 0 < l y}
    IsOpen D ∧ Convex ℝ D ∧ {y ∈ unitClosedSquare | 0 ≤ l y} ⊆ closure D := by
  dsimp only
  have hop : IsOpen {y | 0 < l y} := isOpen_lt continuous_const hl
  have hmem : c ∈ closure unitOpenSquare := square_closure.symm ▸ hc
  obtain ⟨z, hz, hz'⟩ := mem_closure_iff_nhds.mp hmem _ (hop.mem_nhds hcl)
  refine ⟨open_square_open.inter hop, ?_, ?_⟩
  · intro x hx y hy r t hr ht hrs
    refine ⟨open_square_convex hx.1 hy.1 hr ht hrs, ?_⟩
    change 0 < l (r • x + t • y)
    rw [hm _ _ _ _ hrs]
    rcases hr.eq_or_lt with rfl | hr'
    · simp only [zero_add] at hrs
      simp [hrs, hy.2]
    · exact add_pos_of_pos_of_nonneg (mul_pos hr' hx.2) (mul_nonneg ht hy.2.le)
  · intro y hy
    have hys : y ∈ closure unitOpenSquare := square_closure.symm ▸ hy.1
    have hos : openSegment ℝ z y ⊆ {w ∈ unitOpenSquare | 0 < l w} := by
      intro w hw
      have hwq := open_square_convex.openSegment_interior_closure_subset_interior
        (open_square_open.interior_eq.symm ▸ hz') hys hw
      obtain ⟨r, t, hr, ht, hrs, rfl⟩ := hw
      refine ⟨interior_subset hwq, ?_⟩
      change 0 < l (r • z + t • y)
      rw [hm _ _ _ _ hrs]
      exact add_pos_of_pos_of_nonneg (mul_pos hr hz) (mul_nonneg ht.le hy.2)
    apply closure_mono hos
    rw [closure_openSegment]
    exact right_mem_segment ℝ z y

private theorem corner_geometry {v : ℝ × ℝ → ℝ} {c b₁ b₂ : ℝ × ℝ}
    (hc : IsCornerCutoffChord v c b₁ b₂) :
    IsOpen (cornerOpenTriangle c b₁ b₂) ∧ Convex ℝ (cornerOpenTriangle c b₁ b₂) ∧
      segment ℝ b₁ b₂ ⊆ closure (cornerOpenTriangle c b₁ b₂) := by
  have aux (l : ℝ × ℝ → ℝ) (hl : Continuous l)
      (hm : ∀ (x y : ℝ × ℝ) (r t : ℝ), r + t = 1 → l (r • x + t • y) = r * l x + t * l y)
      (hQ : c ∈ unitClosedSquare) (hp : 0 < l c)
      (h₁ : l b₁ = 0) (h₂ : l b₂ = 0) :
      IsOpen {y ∈ unitOpenSquare | 0 < l y} ∧ Convex ℝ {y ∈ unitOpenSquare | 0 < l y} ∧
        segment ℝ b₁ b₂ ⊆ closure {y ∈ unitOpenSquare | 0 < l y} := by
    obtain ⟨ho, hv, hs⟩ := affine_cut_geometry l hl hm hQ hp
    refine ⟨ho, hv, fun y hy => hs ⟨?_, ?_⟩⟩
    · exact square_convex.segment_subset hc.1.1 hc.2.1.1 hy
    · obtain ⟨r, t, _, _, hrs, rfl⟩ := hy
      simp [hm _ _ _ _ hrs, h₁, h₂]
  rcases hc.2.2.2.2.2 with ⟨rfl, α, β, hβ, hα, rfl, rfl⟩ |
    ⟨rfl, α, β, hβ, hα, rfl, rfl⟩ | ⟨rfl, α, β, hα, hβ, rfl, rfl⟩
  · simp only [cornerOpenTriangle]
    have H := aux (fun y => α * (y.2 - β) - (1 - β) * y.1) (by fun_prop)
      (by intro x y r t h; rw [show t = 1 - r by linarith]; simp [smul_eq_mul]; ring) (by norm_num [unitClosedSquare])
      (by simpa using mul_pos hα.1 (sub_pos.mpr hβ.2)) (by simp) (by simp; ring)
    simpa [sub_pos] using H
  · simp only [cornerOpenTriangle, show ((1 : ℝ), (0 : ℝ)) ≠ (0, 1) by norm_num, ite_false]
    have H := aux (fun y => α * (y.1 - β) - (1 - β) * y.2) (by fun_prop)
      (by intro x y r t h; rw [show t = 1 - r by linarith]; simp [smul_eq_mul]; ring) (by norm_num [unitClosedSquare])
      (by simpa using mul_pos hα.1 (sub_pos.mpr hβ.2)) (by simp) (by simp; ring)
    simpa [sub_pos] using H
  · simp only [cornerOpenTriangle, show ((1 : ℝ), (1 : ℝ)) ≠ (0, 1) by norm_num,
      show ((1 : ℝ), (1 : ℝ)) ≠ (1, 0) by norm_num, ite_false]
    apply aux (fun y => (1 - β) * (y.1 - α) + (1 - α) * (y.2 - 1))
    · fun_prop
    · intro x y r t h
      rw [show t = 1 - r by linarith]
      simp [smul_eq_mul]
      ring
    · norm_num [unitClosedSquare]
    · simpa using mul_pos (sub_pos.mpr hβ.2) (sub_pos.mpr hα.2)
    · simp
    · simp
      ring

/-- Concrete corner-triangle cut variational identity using explicit `rcFirstVarOn`,
`cornerChordFlux c b₁ b₂`, `dirichletDiffOn`, and `hZeroGradRigidity` on `cornerOpenTriangle c b₁ b₂`. -/
theorem derived_corner_variational_identity
    (M : Ch2OriginalModel) {a : ℝ} (ha : 0 < a) {c b₁ b₂ : ℝ × ℝ}
    (hc : IsCornerCutoffChord (M.v a) c b₁ b₂) :
    let D := cornerOpenTriangle c b₁ b₂
    let L_D := fun φ : ℝ × ℝ → ℝ => rcFirstVarOn D a (M.v a) φ - cornerChordFlux c b₁ b₂ φ
    let D_D := dirichletDiffOn D (M.v a) (cornerQuadratic a c)
    0 ≤ L_D (cornerQuadratic a c) ∧
    L_D (M.v a) = 0 ∧
    0 ≤ D_D ∧
    L_D (cornerQuadratic a c) - L_D (M.v a) = -D_D ∧
    (D_D = 0 → ∃ k : ℝ, ∀ y ∈ segment ℝ b₁ b₂, M.v a y = cornerQuadratic a c y + k) := by
  dsimp only
  let D := cornerOpenTriangle c b₁ b₂
  let q := cornerQuadratic a c
  have hq (y : ℝ × ℝ) := (cornerQuadratic_pde_and_edge_flux a c).1 y
  have hql : IsLipschitzOnSquare q := square_lip_of_fderiv (by fun_prop) (by fun_prop) (fun y _ => hq y)
  obtain ⟨ho, hco, hs⟩ := corner_geometry hc
  have hsub : D ⊆ unitOpenSquare := by
    unfold D cornerOpenTriangle
    split_ifs <;> exact fun _ hy => hy.1
  obtain ⟨h₁, h₂⟩ := M.hMRZ_Eq1_CornerCut a c b₁ b₂ ha hc
  have h₃ := M.hIBP_CornerQuadratic a c b₁ b₂ ha hc
  have hD : 0 ≤ dirichletDiffOn D (M.v a) q :=
    integral_nonneg (fun _ => add_nonneg (sq_nonneg _) (sq_nonneg _))
  have hid :
      rcFirstVarOn D a q q - rcFirstVarOn D a q (M.v a) -
        (rcFirstVarOn D a (M.v a) q - rcFirstVarOn D a (M.v a) (M.v a)) =
        dirichletDiffOn D (M.v a) q := by
    have hqc : ConvexOn ℝ unitClosedSquare q := by
      have hv (i : ℝ × ℝ →ₗ[ℝ] ℝ) (b : ℝ) :
          ConvexOn ℝ unitClosedSquare (fun y => (i y - b)^2) := by
        refine ⟨square_convex, ?_⟩
        intro x hx y hy r t hr ht hrt
        simp only [map_add, map_smul, smul_eq_mul]
        have he : r * (i x - b) ^ 2 + t * (i y - b) ^ 2 -
            (r * i x + t * i y - b) ^ 2 = r * t * (i x - i y) ^ 2 := by
          rw [show t = 1 - r by linarith]
          ring
        exact sub_nonneg.mp (he.symm ▸ mul_nonneg (mul_nonneg hr ht) (sq_nonneg _))
      have H := ((hv (LinearMap.fst ℝ ℝ ℝ) c.1).add (hv (LinearMap.snd ℝ ℝ ℝ) c.2)).smul
        (by norm_num : (0 : ℝ) ≤ 3 / 4)
      let L := ((a + c.1) • LinearMap.fst ℝ ℝ ℝ + (a + c.2) • LinearMap.snd ℝ ℝ ℝ)
      apply (H.add ((L.convexOn square_convex).add
        (convexOn_const (-((a + c.1) * c.1 + (a + c.2) * c.2)) square_convex))).congr
      intro y _
      simp [L, q, cornerQuadratic]
      ring
    have hqt : ContinuousOn q unitClosedSquare := fun y _ => (hq y).continuousAt.continuousWithinAt
    obtain ⟨_, _, hvq, hvv, hqq, hqv, _⟩ := M.hRCIntegrable D hsub ho.measurableSet a ha.le
      _ q (M.hConv a ha) (M.hCont a ha) (M.hLip a ha) hqc hqt hql
    unfold rcFirstVarOn dirichletDiffOn
    rw [← integral_sub hqq hqv, ← integral_sub hvq hvv]
    rw [← integral_sub
      (f := fun y => rcFirstVarIntegrand a q q y - rcFirstVarIntegrand a q (M.v a) y)
      (g := fun y => rcFirstVarIntegrand a (M.v a) q y - rcFirstVarIntegrand a (M.v a) (M.v a) y)
      (hqq.sub hqv) (hvq.sub hvv)]
    congr 1
    funext y
    unfold rcFirstVarIntegrand sqDist2D
    ring
  refine ⟨h₁, h₂, hD, by linarith, ?_⟩
  intro hzero
  obtain ⟨k, hk⟩ := M.hZeroGradRigidity D ho hco.isPreconnected hsub _ q (M.hLip a ha) hql hzero
  exact ⟨-k, fun y hy => by linarith [hk y (hs hy)]⟩

private theorem cutoff_le_of_kappa_le {b S : ℝ} (hb : 0 ≤ b) (hS : 0 < S)
    (hκ : kappa S ≤ b) : exclCutoff b ≤ S := by
  obtain ⟨ht, _, _, he⟩ := exclCutoff_spec_and_kappa_inv hb
  by_contra! hn
  have hi := one_div_lt_one_div_of_lt (show 0 < 2 * S by positivity)
    (show 2 * S < 2 * exclCutoff b by linarith)
  unfold kappa at hκ he
  linarith

private theorem cutoff_lt_of_kappa_lt {b S : ℝ} (hb : 0 ≤ b) (hS : 0 < S)
    (hκ : kappa S < b) : exclCutoff b < S := by
  refine lt_of_le_of_ne (cutoff_le_of_kappa_le hb hS hκ.le) ?_
  intro he
  rw [← he, (exclCutoff_spec_and_kappa_inv hb).2.2.2] at hκ
  exact (lt_irrefl _ hκ)

private theorem profile_slope_at_cut {b S : ℝ} (hb : 0 ≤ b) (hS : exclCutoff b ≤ S) :
    innerProfileDeriv b S = b - kappa S := by
  rcases hS.eq_or_lt with rfl | ht
  · rw [innerProfileDeriv, ite_eq_left le_rfl, (exclCutoff_spec_and_kappa_inv hb).2.2.2, sub_self]
  · rw [innerProfileDeriv, ite_eq_right ht.not_ge, kappa]
    ring

private theorem inner_profile_regular {b : ℝ} (hb : 0 ≤ b) :
    ConvexOn ℝ unitClosedSquare (fun y => innerProfile b (coordSum y)) ∧
    ContinuousOn (fun y => innerProfile b (coordSum y)) unitClosedSquare ∧
    IsLipschitzOnSquare (fun y => innerProfile b (coordSum y)) := by
  obtain ⟨hd, hc, _, _, _⟩ := innerProfile_hasDerivAt_and_convex hb
  have hs : Continuous coordSum := continuous_fst.add continuous_snd
  have hpos := (exclCutoff_spec_and_kappa_inv hb).1
  let F := fun t : ℝ => b + (3 / 4) * t - 1 / (2 * max t (exclCutoff b))
  have hF : Continuous F := by
    unfold F
    refine (continuous_const.add (continuous_const.mul continuous_id)).sub
      (continuous_const.div (continuous_const.mul (continuous_id.max continuous_const)) ?_)
    intro x
    exact mul_ne_zero (by norm_num : (2 : ℝ) ≠ 0) (hpos.trans_le (le_max_right _ _)).ne'
  have hf : Continuous (innerProfileDeriv b) := by
    have he : innerProfileDeriv b = fun t =>
        if t ≤ exclCutoff b then 0 else F t := by
      funext t
      by_cases ht : t ≤ exclCutoff b
      · simp [innerProfileDeriv, ht]
      · simp [innerProfileDeriv, ht, F, max_eq_left (le_of_not_ge ht)]
    rw [he]
    apply Continuous.if_le continuous_const hF continuous_id continuous_const
    intro x hx
    change x = exclCutoff b at hx
    subst x
    have hk := (exclCutoff_spec_and_kappa_inv hb).2.2.2
    change (0 : ℝ) = b + (3 / 4) * exclCutoff b - 1 / (2 * max (exclCutoff b) (exclCutoff b))
    rw [max_self]
    unfold kappa at hk
    linarith
  let L := ContinuousLinearMap.fst ℝ ℝ ℝ + ContinuousLinearMap.snd ℝ ℝ ℝ
  have hp (y : ℝ × ℝ) : HasFDerivAt (fun z => innerProfile b (coordSum z))
      (innerProfileDeriv b (coordSum y) • ContinuousLinearMap.fst ℝ ℝ ℝ +
        innerProfileDeriv b (coordSum y) • ContinuousLinearMap.snd ℝ ℝ ℝ) y := by
    convert (hd (coordSum y)).comp_hasFDerivAt y L.hasFDerivAt using 1
    · rfl
    · apply ContinuousLinearMap.ext
      intro z
      simp [L]
  refine ⟨?_, fun y _ => (hp y).continuousAt.continuousWithinAt,
    square_lip_of_fderiv (hf.comp hs).continuousOn (hf.comp hs).continuousOn (fun y _ => hp y)⟩
  have hcv := hc.comp_linearMap L.toLinearMap
  exact hcv.subset (fun _ _ => Set.mem_univ _) square_convex

private theorem sw_cut_flux_of_balance (M : Ch2OriginalModel) {a S h p : ℝ}
    (ha : 0 < a) (hc : HasPaidSWChordAt (M.v a) S) (hp : 0 < p)
    (hsupp : IsSupportingAffine (M.v a) h (p, p))
    (hcontact : affineContactSet (M.v a) h (p, p) = swChord S) :
    S ≤ Real.sqrt (2 / 3) ∧ kappa S < a ∧ p = a - kappa S := by
  obtain ⟨hbal, hpa⟩ := swChord_cutMassBalance_and_slope_le_a M ha hc hp hsupp hcontact
  obtain ⟨_, he, hk, hS⟩ := slope_formula_and_cutoff_bounds_of_cutBalance (h := h) hc.1.1 hp hbal hpa
  exact ⟨hS, hk, he⟩

/-- Concrete inner-triangle variational identity & uniqueness via `rcCutEnergy (swOpenTriangle S)`,
`rcCutFirstVar`, `dirichletDiffOn`, `hIBP_InnerProfile`, `hMRZ_Eq1_SWCut`, and `hZeroGradRigidity`. -/
theorem derived_inner_triangle_uniqueness_of_rochet_chone
    (M : Ch2OriginalModel) {a S : ℝ} (ha : 0 < a)
    (hc : HasPaidSWChordAt (M.v a) S) :
    let k := rcCutFlux a S (innerProfileDeriv a S)
    let J_T := rcCutEnergy (swOpenTriangle S) a S k
    let L_T := rcCutFirstVar (swOpenTriangle S) a S k 1
    let D_T := dirichletDiffOn (swOpenTriangle S)
    S ≤ Real.sqrt (2 / 3) ∧
    kappa S < a ∧
    (∀ φ : ℝ × ℝ → ℝ, ConvexOn ℝ unitClosedSquare φ → ContinuousOn φ unitClosedSquare →
      IsLipschitzOnSquare φ → L_T (fun y => innerProfile a (coordSum y)) φ = innerFirstVariation a S φ) ∧
    J_T (M.v a) - J_T (fun y => innerProfile a (coordSum y)) =
      (L_T (fun y => innerProfile a (coordSum y)) (M.v a) -
        L_T (fun y => innerProfile a (coordSum y)) (fun y => innerProfile a (coordSum y))) +
      (1 / 2) * D_T (M.v a) (fun y => innerProfile a (coordSum y)) ∧
    D_T (M.v a) (fun y => innerProfile a (coordSum y)) = 0 ∧
    (∀ y ∈ swTriangle S, M.v a y = innerProfile a (coordSum y)) ∧
    (∀ y ∈ unitClosedSquare, S < coordSum y →
      innerProfile a S + innerProfileDeriv a S * (coordSum y - S) < M.v a y) := by
  dsimp only
  let u := fun y => innerProfile a (coordSum y)
  let D := swOpenTriangle S
  obtain ⟨h, p, hp, _, hsup, hc₀⟩ := hc.2
  obtain ⟨hS, hκ, hpκ⟩ := sw_cut_flux_of_balance M ha hc hp hsup hc₀
  have hcut := cutoff_lt_of_kappa_lt ha.le hc.1.1 hκ
  have hep : innerProfileDeriv a S = p := (profile_slope_at_cut ha.le hcut.le).trans hpκ.symm
  have hIBP := M.hIBP_InnerProfile a S
  have hvar (φ : ℝ × ℝ → ℝ) (hv : ConvexOn ℝ unitClosedSquare φ)
      (ht : ContinuousOn φ unitClosedSquare) (hl : IsLipschitzOnSquare φ) :=
    hIBP φ ha.le hcut.le hS hv ht hl
  obtain ⟨huc, hut, hul⟩ := inner_profile_regular ha.le
  have heq := M.hMRZ_Eq1_SWCut a S ha hc h p hp hsup hc₀
  rw [← hep] at heq
  have hsD : {y ∈ unitClosedSquare | 0 ≤ S - coordSum y} ⊆ closure D := by
    exact (affine_cut_geometry (fun y => S - coordSum y) (by unfold coordSum; fun_prop)
      (by intro x y r t h; rw [show t = 1 - r by linarith]; simp [coordSum, smul_eq_mul]; ring)
      (c := (0, 0)) (by norm_num [unitClosedSquare])
      (by simpa [coordSum] using hc.1.1)).2.2.trans (closure_mono (fun _ hy => ⟨hy.1, sub_pos.mp hy.2⟩))
  have hg : IsOpen D ∧ Convex ℝ D := by
    have H := affine_cut_geometry (fun y => S - coordSum y) (by unfold coordSum; fun_prop)
      (by intro x y r t h; rw [show t = 1 - r by linarith]; simp [coordSum, smul_eq_mul]; ring)
      (c := (0, 0)) (by norm_num [unitClosedSquare]) (by simpa [coordSum] using hc.1.1)
    have he : D = {y ∈ unitOpenSquare | 0 < S - coordSum y} := by
      ext y
      simp [D, swOpenTriangle, sub_pos]
    exact he ▸ ⟨H.1, H.2.1⟩
  have hsub : D ⊆ unitOpenSquare := fun _ hy => hy.1
  have HI := M.hRCIntegrable D hsub hg.1.measurableSet a ha.le u (M.v a)
    huc hut hul (M.hConv a ha) (M.hCont a ha) (M.hLip a ha)
  obtain ⟨hD, hf, hr⟩ := rcEnergyOn_bregman_identities HI
  have hsym : dirichletDiffOn D u (M.v a) = dirichletDiffOn D (M.v a) u := by
    unfold dirichletDiffOn
    congr 1
    funext y
    unfold sqDist2D
    ring
  rw [hsym] at hD hf hr
  let k := rcCutFlux a S (innerProfileDeriv a S)
  let J := rcCutEnergy D a S k
  let L := rcCutFirstVar D a S k 1
  have hforward : J (M.v a) - J u = L u (M.v a) - L u u +
      (1 / 2) * dirichletDiffOn D (M.v a) u := by
    dsimp [J, L, rcCutEnergy, rcCutFirstVar]
    linarith
  have hreverse : J (M.v a) - J u = L (M.v a) (M.v a) - L (M.v a) u -
      (1 / 2) * dirichletDiffOn D (M.v a) u := by
    dsimp [J, L, rcCutEnergy, rcCutFirstVar]
    linarith
  obtain ⟨hn, hzero⟩ := innerFirstVariation_nonneg_and_zero_on_profile ha.le hcut.le hS
  have hn' := hn (M.hConv a ha) (M.hCont a ha) (M.hNonneg a ha)
  have hJ1 := hvar _ (M.hConv a ha) (M.hCont a ha) (M.hLip a ha)
  have hJ2 := hvar u huc hut hul
  change L u (M.v a) = _ at hJ1
  change L u u = _ at hJ2
  have hD0 : dirichletDiffOn D (M.v a) u = 0 := by
    linarith [heq.2.1, heq.2.2.1]
  obtain ⟨c, hcr⟩ := M.hZeroGradRigidity D hg.1 hg.2.isPreconnected hsub
    (M.v a) u (M.hLip a ha) hul hD0
  have h00 : (0, 0) ∈ unitClosedSquare := by norm_num [unitClosedSquare]
  obtain ⟨d, hd, hvd⟩ := M.hZeroDiagNbhd a ha
  have hv0 := hvd 0 ⟨le_rfl, hd.1.le⟩
  have hcval := hcr (0, 0) (hsD ⟨h00, by simpa [coordSum] using hc.1.1.le⟩)
  have hu0 : u (0, 0) = 0 := by
    simp [u, coordSum, innerProfile, (exclCutoff_spec_and_kappa_inv ha.le).1.le]
  have hcval0 : c = 0 := by linarith
  have hinner (y : ℝ × ℝ) (hy : y ∈ swTriangle S) : M.v a y = u y := by
    simpa [hcval0] using (hcr y (hsD ⟨hy.1, sub_nonneg.mpr hy.2⟩)).symm
  refine ⟨hS, hκ, hvar, hforward, hD0, hinner, fun y hy hyS => ?_⟩
  have hSsq : (S, 0) ∈ unitClosedSquare :=
    ⟨⟨hc.1.1.le, hc.1.2.le⟩, ⟨le_rfl, zero_le_one⟩⟩
  have hyc : (S, 0) ∈ swChord S := ⟨hSsq, by simp [coordSum]⟩
  have hInt := hinner (S, 0) ⟨hSsq, hyc.2.le⟩
  rw [← hc₀] at hyc
  have hh : innerProfile a S = h + p * S := by
    have h := hyc.2
    change M.v a (S, 0) = _ at h
    rw [h] at hInt
    simpa [u, coordSum] using hInt.symm
  have hy' := hsup y hy
  have hn : y ∉ affineContactSet (M.v a) h (p, p) := by
    rw [hc₀]
    exact fun h => hyS.ne h.2.symm
  have hlt : h + p * y.1 + p * y.2 < M.v a y :=
    lt_of_le_of_ne hy' (fun he => hn ⟨hy, he.symm⟩)
  rw [hh, hep]
  change _ + p * (y.1 + y.2 - S) < _
  linarith

private theorem square_lip_paste {F u w : ℝ × ℝ → ℝ} {S : ℝ}
    (hu : IsLipschitzOnSquare u) (hw : IsLipschitzOnSquare w)
    (hFu : ∀ y ∈ unitClosedSquare, coordSum y ≤ S → F y = u y)
    (hFw : ∀ y ∈ unitClosedSquare, S ≤ coordSum y → F y = w y) :
    IsLipschitzOnSquare F := by
  obtain ⟨A, ha, hA⟩ := hu
  obtain ⟨B, _, hB⟩ := hw
  let L := max A B
  let D : (ℝ × ℝ) → (ℝ × ℝ) → ℝ := fun x y => |x.1 - y.1| + |x.2 - y.2|
  have DL (x y : ℝ × ℝ) : 0 ≤ D x y := add_nonneg (abs_nonneg _) (abs_nonneg _)
  have hsym (x y : ℝ × ℝ) : D x y = D y x := by simp only [D, abs_sub_comm]
  have hleft (x y : ℝ × ℝ) (hx : x ∈ unitClosedSquare) (hy : y ∈ unitClosedSquare)
      (hxS : coordSum x ≤ S) (hyS : coordSum y ≤ S) : |F x - F y| ≤ L * D x y := by
    rw [hFu x hx hxS, hFu y hy hyS]
    exact (hA x hx y hy).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (DL _ _))
  have hright (x y : ℝ × ℝ) (hx : x ∈ unitClosedSquare) (hy : y ∈ unitClosedSquare)
      (hxS : S ≤ coordSum x) (hyS : S ≤ coordSum y) : |F x - F y| ≤ L * D x y := by
    rw [hFw x hx hxS, hFw y hy hyS]
    exact (hB x hx y hy).trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (DL _ _))
  have hcross (x y : ℝ × ℝ) (hx : x ∈ unitClosedSquare) (hy : y ∈ unitClosedSquare)
      (hxS : coordSum x ≤ S) (hyS : S < coordSum y) : |F x - F y| ≤ L * D x y := by
    let r := (S - coordSum x) / (coordSum y - coordSum x)
    have hden := sub_pos.mpr (hxS.trans_lt hyS)
    have hr0 : 0 ≤ r := div_nonneg (sub_nonneg.mpr hxS) hden.le
    have hr1 : r ≤ 1 := (div_le_one hden).mpr (sub_le_sub_right hyS.le _)
    let z := (1 - r) • x + r • y
    have hz := square_convex hx hy (sub_nonneg.mpr hr1) hr0 (show 1-r+r=1 by ring)
    have hzS : coordSum z = S := by
      have he : r * (coordSum y - coordSum x) = S - coordSum x :=
        div_mul_cancel₀ _ hden.ne'
      dsimp [z, coordSum] at he ⊢
      linarith
    have hdist₁ : D x z = r * D x y := by
      dsimp [D, z]
      rw [show x.1 - ((1-r)*x.1+r*y.1) = r * (x.1-y.1) by ring,
        show x.2 - ((1-r)*x.2+r*y.2) = r * (x.2-y.2) by ring]
      simp only [abs_mul, abs_of_nonneg hr0, mul_add]
    have hdist₂ : D z y = (1 - r) * D x y := by
      dsimp [D, z]
      rw [show (1-r)*x.1+r*y.1-y.1 = (1-r)*(x.1-y.1) by ring,
        show (1-r)*x.2+r*y.2-y.2 = (1-r)*(x.2-y.2) by ring]
      simp only [abs_mul, abs_of_nonneg (sub_nonneg.mpr hr1), mul_add]
    calc
      |F x - F y| ≤ |F x - F z| + |F z - F y| := by
        simpa only [sub_add_sub_cancel] using abs_add_le (F x - F z) (F z - F y)
      _ ≤ L * D x z + L * D z y :=
        add_le_add (hleft x z hx hz hxS hzS.le) (hright z y hz hy hzS.ge hyS.le)
      _ = L * D x y := by rw [hdist₁, hdist₂]; ring
  refine ⟨L, ha.trans (le_max_left _ _), fun x hx y hy => ?_⟩
  by_cases hxS : coordSum x ≤ S
  · rcases le_or_gt (coordSum y) S with hyS | hyS
    · exact hleft _ _ hx hy hxS hyS
    · exact hcross _ _ hx hy hxS hyS
  · rcases le_or_gt (coordSum y) S with hyS | hyS
    · change |F x - F y| ≤ L * D x y
      rw [abs_sub_comm, hsym]
      exact hcross _ _ hy hx hyS (lt_of_not_ge hxS)
    · exact hright _ _ hx hy (le_of_not_ge hxS) hyS.le

private theorem first_var_partition {S a : ℝ} {v φ : ℝ × ℝ → ℝ}
    (hS0 : 0 < S) (hS1 : S < 1)
    (hi : IntegrableOn (rcFirstVarIntegrand a v φ) unitOpenSquare volume) :
    rcFirstVarOn unitOpenSquare a v φ =
      rcFirstVarOn (swOpenTriangle S) a v φ + rcFirstVarOn (swOpenExterior S) a v φ := by
  have hs : Continuous coordSum := continuous_fst.add continuous_snd
  have he : IsOpen (swOpenExterior S) := open_square_open.inter (isOpen_lt continuous_const hs)
  have hline : volume (swChord S) = 0 := (volume_swChord_zero_and_triangle_area hS0 hS1).1
  have hQ : unitOpenSquare =ᵐ[volume] swOpenTriangle S ∪ swOpenExterior S := by
    have H : ∀ᵐ y ∂(volume : Measure (ℝ × ℝ)), y ∉ swChord S :=
      ae_iff.mpr (by simpa using hline)
    filter_upwards [H] with y hy
    refine ⟨fun h => ?_, fun h => h.elim And.left And.left⟩
    have hc : y ∈ unitClosedSquare := ⟨⟨h.1.1.le, h.1.2.le⟩, ⟨h.2.1.le, h.2.2.le⟩⟩
    exact (lt_or_gt_of_ne (fun h => hy ⟨hc, h⟩)).elim (fun h' => Or.inl ⟨h, h'⟩)
      (fun h' => Or.inr ⟨h, h'⟩)
  unfold rcFirstVarOn
  rw [setIntegral_congr_set hQ]
  exact setIntegral_union (Set.disjoint_left.mpr (fun _ ht he' => lt_asymm ht.2 he'.2))
    he.measurableSet (hi.mono_set (fun _ h => h.1)) (hi.mono_set (fun _ h => h.1))

/-- Concrete exact continuation minimality for `rochetChoneJ b` with explicit `V_b`,
exterior cut first variation `L_ext = rcCutFirstVar (swOpenExterior S) a S k (-1) (M.v a)`,
and `D_b = dirichletDiffOn unitOpenSquare V_b`. -/
theorem derived_exact_continuation_minimality_of_rochet_chone
    (M : Ch2OriginalModel) {a b S : ℝ} (ha : 0 < a)
    (hc : HasPaidSWChordAt (M.v a) S) (hkb : kappa S ≤ b) :
    let V_b := continuationProfile a b S (M.v a)
    let k := rcCutFlux b S (innerProfileDeriv b S)
    let L_ext := rcCutFirstVar (swOpenExterior S) a S k (-1) (M.v a)
    let D_b := dirichletDiffOn unitOpenSquare V_b
    ConvexOn ℝ unitClosedSquare V_b ∧
    ContinuousOn V_b unitClosedSquare ∧
    IsLipschitzOnSquare V_b ∧
    (∀ y ∈ unitClosedSquare, 0 ≤ V_b y) ∧
    L_ext V_b = 0 ∧
    (∀ φ : ℝ × ℝ → ℝ, ConvexOn ℝ unitClosedSquare φ → ContinuousOn φ unitClosedSquare →
      IsLipschitzOnSquare φ → (∀ y ∈ unitClosedSquare, 0 ≤ φ y) →
      0 ≤ D_b φ ∧
      0 ≤ L_ext φ ∧
      rochetChoneJ b φ - rochetChoneJ b V_b =
        (innerFirstVariation b S φ - innerFirstVariation b S (fun y => innerProfile b (coordSum y))) +
        (L_ext φ - L_ext V_b) + (1 / 2) * D_b φ ∧
      rochetChoneJ b V_b ≤ rochetChoneJ b φ) ∧
    (∀ y ∈ unitClosedSquare, M.v b y = V_b y) := by
  dsimp only
  let V := continuationProfile a b S (M.v a)
  let u := fun y => innerProfile b (coordSum y)
  let T := swOpenTriangle S
  let E := swOpenExterior S
  let k := rcCutFlux b S (innerProfileDeriv b S)
  let L := rcCutFirstVar E a S k (-1) (M.v a)
  let ℓ := fun y : ℝ × ℝ => innerProfile b S - innerProfile a S - (b-a)*S + (b-a)*coordSum y
  have hS0 := hc.1.1
  have hS1 := hc.1.2
  obtain ⟨hS, hκ, _, _, _, hinner, hext⟩ :=
    derived_inner_triangle_uniqueness_of_rochet_chone M ha hc
  have hk0 : 0 ≤ kappa S := by
    have hsq := (Real.le_sqrt hS0.le (by norm_num : (0 : ℝ) ≤ 2/3)).mp hS
    unfold kappa
    apply sub_nonneg.mpr
    apply (le_div_iff₀ (show 0 < 2*S by positivity)).mpr
    nlinarith
  have hb := hk0.trans hkb
  have hcut := cutoff_le_of_kappa_le hb hS0 hkb
  have hcutA := cutoff_lt_of_kappa_lt ha.le hS0 hκ
  obtain ⟨hcV, hnV, _, _⟩ := continuationProfile_convex_nonneg_and_zeroSet
    ha.le hb hS0 hS1 hS hcutA hcut (M.hConv a ha) hinner hext
  have htV := continuationProfile_continuousOn (b := b) hS0 (M.hCont a ha) hinner
  obtain ⟨huc, hut, hul⟩ := inner_profile_regular hb
  have hsum : Continuous coordSum := continuous_fst.add continuous_snd
  let A := ContinuousLinearMap.fst ℝ ℝ ℝ + ContinuousLinearMap.snd ℝ ℝ ℝ
  have hdℓ (y : ℝ × ℝ) : HasFDerivAt ℓ
      ((b-a) • ContinuousLinearMap.fst ℝ ℝ ℝ + (b-a) • ContinuousLinearMap.snd ℝ ℝ ℝ) y := by
    convert ((A.hasFDerivAt (x := y)).const_mul (b-a)).const_add
      (innerProfile b S - innerProfile a S - (b-a)*S) using 1
    · rfl
    · simp [A, smul_add]
  have hcℓ : ConvexOn ℝ unitClosedSquare ℓ :=
    (convexOn_const _ square_convex).add (((b-a) • A.toLinearMap).convexOn square_convex)
  have htℓ : ContinuousOn ℓ unitClosedSquare := fun y _ => (hdℓ y).continuousAt.continuousWithinAt
  have hlℓ := square_lip_of_fderiv continuousOn_const continuousOn_const (fun y _ => hdℓ y)
  have heqL (y : ℝ × ℝ) (_ : y ∈ unitClosedSquare) (hy : coordSum y ≤ S) : V y = u y :=
    ite_eq_left hy
  have heqR (y : ℝ × ℝ) (hy : y ∈ unitClosedSquare) (hyS : S ≤ coordSum y) :
      V y = M.v a y + ℓ y := by
    rcases hyS.eq_or_lt with he | he
    · have hi := hinner y ⟨hy, he.ge⟩
      dsimp [V, continuationProfile, ℓ]
      rw [ite_eq_left he.ge, hi, ← he]
      ring
    · dsimp [V, continuationProfile, ℓ]
      rw [ite_eq_right he.not_ge]
      ring
  have hlV : IsLipschitzOnSquare V := by
    obtain ⟨c, hc, hl⟩ := M.hLip a ha
    obtain ⟨d, hd, hℓ⟩ := hlℓ
    apply square_lip_paste hul _ heqL heqR
    refine ⟨c+d, add_nonneg hc hd, fun x hx y hy => ?_⟩
    calc
      |M.v a x + ℓ x - (M.v a y + ℓ y)| ≤ |M.v a x - M.v a y| + |ℓ x - ℓ y| := by
        rw [show M.v a x + ℓ x - (M.v a y + ℓ y) = (M.v a x - M.v a y) + (ℓ x - ℓ y) by ring]
        exact abs_add_le _ _
      _ ≤ (c+d) * (|x.1-y.1| + |x.2-y.2|) := by
        rw [add_mul]
        exact add_le_add (hl x hx y hy) (hℓ x hx y hy)
  obtain ⟨h, p, hp, _, hsup, hcontact⟩ := hc.2
  obtain ⟨_, _, hpκ⟩ := sw_cut_flux_of_balance M ha hc hp hsup hcontact
  have hk : rcCutFlux a S p = k := by
    dsimp [k, rcCutFlux]
    rw [profile_slope_at_cut hb hcut, hpκ]
    congr 1
    ring
  have hsw := M.hMRZ_Eq1_SWCut a S ha hc h p hp hsup hcontact
  dsimp only at hsw
  rw [hk] at hsw
  have hT : IsOpen T := open_square_open.inter (isOpen_lt hsum continuous_const)
  have hE : IsOpen E := open_square_open.inter (isOpen_lt continuous_const hsum)
  have hEs : E ⊆ unitOpenSquare := fun _ hy => hy.1
  have hqc (y : ℝ × ℝ) (hy : y ∈ unitOpenSquare) : y ∈ unitClosedSquare :=
    ⟨⟨hy.1.1.le, hy.1.2.le⟩, ⟨hy.2.1.le, hy.2.2.le⟩⟩
  have hlocalT (y : ℝ × ℝ) (hy : y ∈ T) : V =ᶠ[nhds y] u := by
    filter_upwards [hT.mem_nhds hy] with z hz
    exact heqL z (hqc z hz.1) hz.2.le
  have hlocalE (y : ℝ × ℝ) (hy : y ∈ E) :
      V =ᶠ[nhds y] (fun z => M.v a z + ℓ z) := by
    filter_upwards [hE.mem_nhds hy] with z hz
    exact heqR z (hqc z hz.1) hz.2.le
  have hdV : ∀ᵐ y ∂(volume.restrict E), DifferentiableAt ℝ (M.v a) y :=
    ae_restrict_of_ae_restrict_of_subset hEs
      (M.hRademacher _ (M.hConv a ha) (M.hCont a ha) (M.hLip a ha))
  have hgrad : ∀ᵐ y ∂(volume.restrict E),
      grad2D V y = ((grad2D (M.v a) y).1 + (b-a), (grad2D (M.v a) y).2 + (b-a)) := by
    filter_upwards [hdV, ae_restrict_mem hE.measurableSet] with y hd hy
    rw [grad2D, ((hd.hasFDerivAt.add (hdℓ y)).congr_of_eventuallyEq (hlocalE y hy)).fderiv]
    simp [grad2D]
  have hfirstT (φ : ℝ × ℝ → ℝ) : rcFirstVarOn T b V φ = rcFirstVarOn T b u φ := by
    apply integral_congr_ae
    filter_upwards [ae_restrict_mem hT.measurableSet] with y hy
    simp only [rcFirstVarIntegrand, grad2D, (hlocalT y hy).fderiv_eq]
  have hfirstE (φ : ℝ × ℝ → ℝ) : rcFirstVarOn E b V φ = rcFirstVarOn E a (M.v a) φ := by
    apply integral_congr_ae
    filter_upwards [hgrad] with y hy
    simp [rcFirstVarIntegrand, hy]
    ring
  have hchord (x : ℝ) (hx : x ∈ Set.uIcc 0 S) : (x, S-x) ∈ unitClosedSquare := by
    rw [Set.uIcc_of_le hS0.le] at hx
    exact ⟨⟨hx.1, hx.2.trans hS1.le⟩, ⟨by linarith [hx.2], by linarith [hx.1]⟩⟩
  have hfirstLV : L V = 0 := by
    have hd : ∀ᵐ y ∂(volume.restrict E),
        rcFirstVarIntegrand a (M.v a) V y =
          rcFirstVarIntegrand a (M.v a) (M.v a) y + rcFirstVarIntegrand a (M.v a) ℓ y := by
      filter_upwards [hgrad, ae_restrict_mem hE.measurableSet] with y hd hy
      rw [rcFirstVarIntegrand, hd, heqR y (hqc y hy.1) hy.2.le]
      simp [rcFirstVarIntegrand, grad2D, (hdℓ y).fderiv]
      ring
    obtain ⟨_, _, hiℓ, hiv, _, _, _⟩ := M.hRCIntegrable E hEs hE.measurableSet a ha.le
      _ ℓ (M.hConv a ha) (M.hCont a ha) (M.hLip a ha) hcℓ htℓ hlℓ
    have hsE : rcFirstVarOn E a (M.v a) V =
        rcFirstVarOn E a (M.v a) (M.v a) + rcFirstVarOn E a (M.v a) ℓ := by
      unfold rcFirstVarOn
      rw [integral_congr_ae hd, integral_add hiv hiℓ]
    have huv (f : ℝ × ℝ → ℝ) (hf : ContinuousOn f unitClosedSquare) :
        IntervalIntegrable (fun x => f (x, S-x)) volume 0 S :=
      ((hf.comp (by fun_prop) hchord)).intervalIntegrable
    have hci : chordIntegral S V = chordIntegral S (M.v a) + chordIntegral S ℓ := by
      unfold chordIntegral
      rw [intervalIntegral.integral_congr (g := fun x => M.v a (x,S-x) + ℓ (x,S-x))
        (fun x hx => heqR _ (hchord x hx) (by simp [coordSum])),
        intervalIntegral.integral_add (huv _ (M.hCont a ha)) (huv _ htℓ), mul_add]
    have hzv := hsw.2.2.2.2.1
    have hzℓ := hsw.2.2.2.2.2 (innerProfile b S - innerProfile a S - (b-a)*S) (b-a)
    change L (M.v a) = 0 at hzv
    change L ℓ = 0 at hzℓ
    dsimp [L, rcCutFirstVar] at hzv hzℓ ⊢
    rw [hsE, hci]
    linarith
  have htest (φ : ℝ × ℝ → ℝ) (hcv : ConvexOn ℝ unitClosedSquare φ)
      (hct : ContinuousOn φ unitClosedSquare) (hl : IsLipschitzOnSquare φ)
      (hn : ∀ y ∈ unitClosedSquare, 0 ≤ φ y) :
      0 ≤ dirichletDiffOn unitOpenSquare V φ ∧ 0 ≤ L φ ∧
      rochetChoneJ b φ - rochetChoneJ b V =
        (innerFirstVariation b S φ - innerFirstVariation b S u) +
        (L φ - L V) + (1 / 2) * dirichletDiffOn unitOpenSquare V φ ∧
      rochetChoneJ b V ≤ rochetChoneJ b φ := by
    have hi := M.hRCIntegrable unitOpenSquare (Set.Subset.rfl) open_square_open.measurableSet
      b hb V φ hcV htV hlV hcv hct hl
    obtain ⟨hD, hBr, _⟩ := rcEnergyOn_bregman_identities hi
    have hEφ := hsw.2.2.2.1 φ hcv hct hl
    have hf (ψ : ℝ × ℝ → ℝ) (hiψ : IntegrableOn (rcFirstVarIntegrand b V ψ) unitOpenSquare volume)
        (hcψ : ConvexOn ℝ unitClosedSquare ψ) (htψ : ContinuousOn ψ unitClosedSquare)
        (hlψ : IsLipschitzOnSquare ψ) :
        rcFirstVarOn unitOpenSquare b V ψ = innerFirstVariation b S ψ + L ψ := by
      rw [first_var_partition hS0 hS1 hiψ, hfirstT ψ, hfirstE ψ]
      have hI := M.hIBP_InnerProfile b S ψ hb hcut hS hcψ htψ hlψ
      dsimp [L, rcCutFirstVar] at hI ⊢
      linarith
    have hφ := hf φ hi.2.2.1 hcv hct hl
    have hV := hf V hi.2.2.2.1 hcV htV hlV
    have hInV : innerFirstVariation b S V = innerFirstVariation b S u := by
      have ht0 := (exclCutoff_spec_and_kappa_inv hb).1.le
      have haxis (x : ℝ) (hx : x ∈ Set.Icc 0 S) :
          V (x,0) = u (x,0) ∧ V (0,x) = u (0,x) :=
        ⟨heqL _ ⟨⟨hx.1, hx.2.trans hS1.le⟩, ⟨le_rfl, zero_le_one⟩⟩
          (by simpa [coordSum] using hx.2),
         heqL _ ⟨⟨le_rfl, zero_le_one⟩, ⟨hx.1, hx.2.trans hS1.le⟩⟩
          (by simpa [coordSum] using hx.2)⟩
      have harea : (∫ y in swTriangle (exclCutoff b), V y ∂volume) =
          ∫ y in swTriangle (exclCutoff b), u y ∂volume := by
        have hclosed : IsClosed (swTriangle (exclCutoff b)) :=
          (isClosed_Icc.prod isClosed_Icc).inter (isClosed_le hsum continuous_const)
        exact setIntegral_congr_fun hclosed.measurableSet
          (fun y hy => heqL y hy.1 (hy.2.trans hcut))
      have haxes : (∫ s in (0 : ℝ)..exclCutoff b, V (s,0) + V (0,s)) =
          ∫ s in (0 : ℝ)..exclCutoff b, u (s,0) + u (0,s) := by
        apply intervalIntegral.integral_congr
        intro s hs
        rw [Set.uIcc_of_le ht0] at hs
        obtain ⟨h₁, h₂⟩ := haxis s ⟨hs.1, hs.2.trans hcut⟩
        exact congrArg₂ (· + ·) h₁ h₂
      unfold innerFirstVariation
      rw [harea, haxes]
      congr 1
      apply intervalIntegral.integral_congr
      intro s hs
      rw [Set.uIcc_of_le hcut] at hs
      have hs0 := ht0.trans hs.1
      obtain ⟨h₁, h₂⟩ := haxis s ⟨hs0, hs.2⟩
      have hline : (∫ x in (0 : ℝ)..s, V (x,s-x)) = ∫ x in (0 : ℝ)..s, u (x,s-x) := by
        apply intervalIntegral.integral_congr
        intro x hx
        rw [Set.uIcc_of_le hs0] at hx
        exact heqL _ ⟨⟨hx.1, hx.2.trans (hs.2.trans hS1.le)⟩,
          ⟨by linarith [hx.2], by linarith [hx.1, hs.2]⟩⟩
          (by simpa [coordSum] using hs.2)
      dsimp only
      rw [h₁, h₂, hline]
    change rochetChoneJ b φ - rochetChoneJ b V = _ at hBr
    rw [hφ, hV, hInV] at hBr
    have heq : rochetChoneJ b φ - rochetChoneJ b V =
        (innerFirstVariation b S φ - innerFirstVariation b S u) +
        (L φ - L V) + (1/2) * dirichletDiffOn unitOpenSquare V φ := by linarith
    obtain ⟨hnI, hzI⟩ := innerFirstVariation_nonneg_and_zero_on_profile hb hcut hS
    have hlφ : 0 ≤ L φ := hEφ
    exact ⟨hD, hlφ, heq, by linarith [hnI hcv hct hn]⟩
  exact ⟨hcV, htV, hlV, hnV, hfirstLV, htest,
    M.hRCMinimizerUnique b hb V hcV htV hlV hnV
      (fun φ hc ht hl hn => (htest φ hc ht hl hn).2.2.2)⟩

/-- Concrete boundary perturbation comparison & NE slope lower bound on `rochetChoneJ`
using explicit `dirichletDiffOn unitOpenSquare` and ONE generic `hIBP_MaxPerturb`. -/
theorem derived_small_barrier_and_ne_slope_of_rochet_chone
    (M : Ch2OriginalModel) :
    (∀ a : ℝ, 0 < a → a < 2 →
      let w := fun y => max (smallBarrierH a y - M.v a y) 0
      let v_max := fun y => max (M.v a y) (smallBarrierH a y)
      let D_H := dirichletDiffOn unitOpenSquare (M.v a) v_max
      0 ≤ D_H ∧
      rochetChoneJ a v_max - rochetChoneJ a (M.v a) =
        -(∫ x in (0 : ℝ)..1, w (x, 1)) - (1 / 2) * D_H ∧
      (∀ y ∈ unitClosedSquare, smallBarrierH a y ≤ M.v a y)) ∧
    (∀ a h p : ℝ, 0 < a →
      IsSupportingAffine (M.v a) h (p, p) →
      M.v a (1, 1) = h + 2 * p →
      a + 1 ≤ p) := by
  constructor
  · intro a ha ha₂
    obtain ⟨hc, ht, hwest, hd, hd', _, he, _, hn, _⟩ :=
      smallBarrierH_convex_deriv_and_flux ha.le ha₂.le
    let g : ℝ × ℝ → ℝ := fun y => 3 * max (y.1 - (2 - a) / 3) 0
    have hg : Continuous g := by unfold g; fun_prop
    have hf (y : ℝ × ℝ) : HasFDerivAt (smallBarrierH a)
        (g y • ContinuousLinearMap.fst ℝ ℝ ℝ + a • ContinuousLinearMap.snd ℝ ℝ ℝ) y := by
      convert (((hd y.1).comp_hasFDerivAt y (ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt).add
        (((ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt (x := y)).sub_const 1 |>.const_mul a)) using 1
      rfl
    have hl := square_lip_of_fderiv hg.continuousOn continuousOn_const (fun y _ => hf y)
    have hb := M.hIBP_MaxPerturb a (smallBarrierH a) g (fun _ => a) ha hc ht hl
      hg.continuousOn continuousOn_const (fun y hy hlt => ⟨hf y, 3, 0, ?_, ?_, by norm_num⟩)
    · have hg₀ : (0, 1) ∈ unitClosedSquare :=
        ⟨⟨le_rfl, zero_le_one⟩, ⟨zero_le_one, le_rfl⟩⟩
      have hz := (hwest 1 ⟨zero_le_one, le_rfl⟩).trans (M.hNonneg a ha _ hg₀)
      obtain ⟨hD, hE, hC⟩ := perturb_comparison M ha hc ht hl hg₀ hz
      dsimp only at hb hE hC ⊢
      have hw : (∫ t in (0 : ℝ)..1, (a - g (0, t)) *
          max (smallBarrierH a (0, t) - M.v a (0, t)) 0) = 0 := by
        calc
          _ = ∫ _ in (0 : ℝ)..1, (0 : ℝ) := by
            apply intervalIntegral.integral_congr
            intro t ht'
            rw [Set.uIcc_of_le zero_le_one] at ht'
            dsimp only
            rw [max_eq_right (sub_nonpos.mpr ((hwest t ht').trans
              (M.hNonneg a ha _ ⟨⟨le_rfl, zero_le_one⟩, ht'⟩))), mul_zero]
          _ = 0 := by simp
      change 3 * max (1 - (2 - a) / 3) 0 - (a + 1) = 0 at he
      simp only [g] at hb hw
      simp only [he, hn, hw, sub_self, zero_mul, intervalIntegral.integral_zero, add_zero, zero_add,
        neg_one_mul, intervalIntegral.integral_neg] at hb
      have hi : 0 ≤ ∫ x in (0 : ℝ)..1, max (smallBarrierH a (x, 1) - M.v a (x, 1)) 0 :=
        intervalIntegral.integral_nonneg zero_le_one fun _ _ => le_max_right _ _
      exact ⟨hD, by linarith, hC (by linarith)⟩
    · apply hd'
      by_contra! hn'
      have hyc : y ∈ unitClosedSquare := ⟨⟨hy.1.1.le, hy.1.2.le⟩, ⟨hy.2.1.le, hy.2.2.le⟩⟩
      have hle : smallBarrierH a y ≤ 0 := by
        simp only [smallBarrierH, max_eq_right (sub_nonpos.mpr hn'), zero_pow (by decide : 2 ≠ 0),
          mul_zero, zero_add]
        exact mul_nonpos_of_nonneg_of_nonpos ha.le (sub_nonpos.mpr hy.2.2.le)
      exact (not_lt_of_ge (hle.trans (M.hNonneg a ha _ hyc))) hlt
    · exact hasDerivAt_const _ _
  · intro a h p ha hsupp hcorner
    by_contra! hn
    let ε := min 1 ((a + 1 - p) / 3)
    have hε : 0 < ε := lt_min zero_lt_one (by linarith)
    have hε₁ : ε ≤ 1 := min_le_left _ _
    have hε₂ : ε ≤ (a + 1 - p) / 3 := min_le_right _ _
    have hp : p + (3 / 2) * ε < a + 1 := by linarith
    obtain ⟨hc, ht, hd, hd', _, hlift, _⟩ := nePerturb_convex_deriv_and_flux (h := h) hε hε₁ hp
    let g : ℝ × ℝ → ℝ := fun y => p + (3 / 2) * max (coordSum y - (2 - ε)) 0
    have hg : Continuous g := by unfold g coordSum; fun_prop
    have hf (y : ℝ × ℝ) : HasFDerivAt (nePerturb h p ε)
        (g y • ContinuousLinearMap.fst ℝ ℝ ℝ + g y • ContinuousLinearMap.snd ℝ ℝ ℝ) y := by
      have hs := ((ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt (x := y)).add
        ((ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt (x := y))
      have hh := ((hasDerivAt_id (coordSum y)).const_mul p |>.const_add h).add (hd (coordSum y))
      convert hh.comp_hasFDerivAt y hs using 1
      · rfl
      · apply ContinuousLinearMap.ext
        intro z
        simp [g]
    have hl := square_lip_of_fderiv hg.continuousOn hg.continuousOn (fun y _ => hf y)
    have hactive (y : ℝ × ℝ) (hy : M.v a y < nePerturb h p ε y)
        (hyc : y ∈ unitClosedSquare) : 2 - ε < coordSum y := by
      by_contra! hle
      have hs := hsupp y hyc
      change y.1 + y.2 ≤ 2 - ε at hle
      simp [nePerturb, max_eq_right (sub_nonpos.mpr hle)] at hy
      change h + p * y.1 + p * y.2 ≤ M.v a y at hs
      linarith
    have hb := M.hIBP_MaxPerturb a (nePerturb h p ε) g g ha hc ht hl
      hg.continuousOn hg.continuousOn (fun y hy hlt => ?_)
    · have hz : (0, 0) ∈ unitClosedSquare :=
        ⟨⟨le_rfl, zero_le_one⟩, ⟨le_rfl, zero_le_one⟩⟩
      have hPz : nePerturb h p ε (0, 0) ≤ M.v a (0, 0) :=
        le_of_not_gt (fun hh => by have := hactive _ hh hz; simp [coordSum] at this; linarith)
      obtain ⟨_, _, hC⟩ := perturb_comparison M ha hc ht hl hz hPz
      dsimp only at hb hC
      have hi (f : ℝ → ℝ × ℝ) (k : ℝ × ℝ → ℝ)
          (hsq : ∀ x ∈ Set.Icc (0 : ℝ) 1, f x ∈ unitClosedSquare)
          (hneg : ∀ x ∈ Set.Icc (0 : ℝ) 1, 2 - ε < coordSum (f x) → k (f x) ≤ 0) :
          (∫ t in (0 : ℝ)..1, k (f t) * max (nePerturb h p ε (f t) - M.v a (f t)) 0) ≤ 0 := by
        rw [← neg_nonneg, ← intervalIntegral.integral_neg]
        apply intervalIntegral.integral_nonneg zero_le_one
        intro x hx
        by_cases ht : M.v a (f x) < nePerturb h p ε (f x)
        · exact neg_nonneg.mpr (mul_nonpos_of_nonpos_of_nonneg
            (hneg x hx (hactive _ ht (hsq x hx))) (le_max_right _ _))
        · simp [max_eq_right (sub_nonpos.mpr (le_of_not_gt ht))]
      have hup (y : ℝ × ℝ) (hy : coordSum y ≤ 2) : g y - (a + 1) ≤ 0 := by
        have hmax : max (coordSum y - (2 - ε)) 0 ≤ ε := max_le (by linarith) hε.le
        dsimp [g]
        linarith
      have htop := hi (fun t => (t, 1)) (fun y => g y - (a + 1))
        (fun _ hx => ⟨hx, ⟨zero_le_one, le_rfl⟩⟩)
        (fun x hx _ => hup (x, 1) (by simp [coordSum]; linarith [hx.2]))
      have hright := hi (fun t => (1, t)) (fun y => g y - (a + 1))
        (fun _ hx => ⟨⟨zero_le_one, le_rfl⟩, hx⟩)
        (fun x hx _ => hup (1, x) (by simp [coordSum]; linarith [hx.2]))
      have hleft := hi (fun t => (0, t)) (fun y => a - g y)
        (fun _ hx => ⟨⟨le_rfl, zero_le_one⟩, hx⟩)
        (fun x hx hx' => by simp [coordSum] at hx'; linarith [hx.2])
      have hbot := hi (fun t => (t, 0)) (fun y => a - g y)
        (fun _ hx => ⟨hx, ⟨le_rfl, zero_le_one⟩⟩)
        (fun x hx hx' => by simp [coordSum] at hx'; linarith [hx.2])
      have H := hC (by linarith) (1, 1) ⟨⟨zero_le_one, le_rfl⟩, ⟨zero_le_one, le_rfl⟩⟩
      linarith
    · have hyc : y ∈ unitClosedSquare :=
        ⟨⟨hy.1.1.le, hy.1.2.le⟩, ⟨hy.2.1.le, hy.2.2.le⟩⟩
      have hs := hactive y hlt hyc
      refine ⟨hf y, 3 / 2, 3 / 2, ?_, ?_, by norm_num⟩
      · simpa [g, coordSum, Function.comp_def] using
          (((hd' _ hs).comp y.1 ((hasDerivAt_id y.1).add_const y.2)).const_add p)
      · simpa [g, coordSum, Function.comp_def, add_comm y.1] using
          (((hd' _ hs).comp y.2 ((hasDerivAt_id y.2).const_add y.1)).const_add p)

/-- Derives `Ch2MRZCoreModel.hDiagSecondDerivBound` (`g'(t) - g'(s) ≤ 6 * (t - s)`) from
`M.hMRZ_DiagLeafStructure`, `Foundations.f06_diagonal_hessian_trace_and_det_bound`, symmetry, and finite-set MVT. -/
theorem derived_diagSecondDerivBound
    (M : Ch2OriginalModel) {a : ℝ} (ha : 0 < a) (hno : ¬ HasPaidTwoEndedChord (M.v a))
    {s t : ℝ} (hs0 : 0 < s) (hst : s ≤ t) (ht1 : t < 1) :
    fderiv ℝ (M.v a) (t, t) (1, 1) - fderiv ℝ (M.v a) (s, s) (1, 1) ≤ 6 * (t - s) := by
  let g := fun r : ℝ => fderiv ℝ (M.v a) (r, r) (1, 1)
  obtain ⟨hcont, E, hEf, hstructure⟩ := M.hMRZ_DiagLeafStructure a ha
  have hder (r : ℝ) (hr : r ∈ Set.Ioo (0 : ℝ) 1) (hrE : r ∉ E) :
      ∃ d ≤ 6, HasDerivAt g d r := by
    rcases hstructure r ⟨hr, hrE⟩ with ⟨_, hd⟩ | ⟨α, β, ht, hp, hd⟩ |
      ⟨c, p, hp, hs, hcr, hv, ⟨x₀, d, hd, hline⟩, _, hzero⟩
    · exact ⟨0, by norm_num, hd⟩
    · have H := (Foundations.f06_diagonal_hessian_trace_and_det_bound α β ht hp).1
      exact ⟨2 * (α + β), by linarith, hd⟩
    · let q := fderiv ℝ (M.v a) (r, r) (1, 0)
      have hsym := symmetric_diag_fderiv_and_supporting_slope
        (M.hConv a ha) (M.hSymm a ha) hr (M.hDiagDiff a ha r hr)
      have hpq : p = (q, q) := hsym.2.2.2.2 c p hs hcr
      refine ⟨0, by norm_num, hzero ?_⟩
      intro b hb
      by_contra hne
      let bs := (b.2, b.1)
      have hbs : bs ∈ unitBoundary := ⟨⟨hb.2.1.2, hb.2.1.1⟩,
        fun hu => hb.2.2 ⟨hu.2, hu.1⟩⟩
      have hbsc : bs ∈ affineContactSet (M.v a) c p := by
        refine ⟨hbs.1, ?_⟩
        have he := hb.1.2
        rw [hpq] at he ⊢
        change M.v a (b.2, b.1) = c + q * b.2 + q * b.1
        rw [M.hSymm a ha b hb.2.1]
        change M.v a b = c + q * b.1 + q * b.2 at he
        linarith
      have hne' : b ≠ bs := fun he => hne (congrArg Prod.fst he)
      obtain ⟨u, hu⟩ := hline b hb.1
      obtain ⟨w, hw⟩ := hline bs hbsc
      have huw : u ≠ w := fun he => hne' (by rw [hu, hw, he])
      have hds : coordSum d = 0 := by
        have he : coordSum b = coordSum bs := by simp [coordSum, bs, add_comm]
        rw [hu, hw] at he
        have he' : (u - w) * (d.1 + d.2) = 0 := by
          simp only [coordSum, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd,
            smul_eq_mul] at he
          linarith
        exact (mul_eq_zero.mp he').resolve_left (sub_ne_zero.mpr huw)
      have hsum (y : ℝ × ℝ) (hy : y ∈ affineContactSet (M.v a) c p) :
          coordSum y = coordSum x₀ := by
        obtain ⟨k, rfl⟩ := hline y hy
        change d.1 + d.2 = 0 at hds
        simp only [coordSum, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
        linear_combination k * hds
      have hpos (y : ℝ × ℝ) (hy : y ∈ affineContactSet (M.v a) c p) : 0 < M.v a y := by
        have hys := (hsum y hy).trans (hsum (r, r) hcr).symm
        change y.1 + y.2 = r + r at hys
        have he := hy.2
        have he' := hcr.2
        rw [hpq] at he he'
        change M.v a y = c + q * y.1 + q * y.2 at he
        change M.v a (r, r) = c + q * r + q * r at he'
        linarith [congrArg (q * ·) hys]
      exact hno ⟨c, p, hp, hs, hpos, ⟨x₀, d, hd, hline⟩, ⟨(r, r), hcr, hr, hr⟩,
        b, hb, bs, ⟨hbsc, hbs⟩, hne'⟩
  change g t - g s ≤ _
  generalize hn : (E ∩ Set.Ioo s t).ncard = n
  induction n using Nat.strong_induction_on generalizing s t with
  | ind n ih =>
    by_cases he : (E ∩ Set.Ioo s t).Nonempty
    · obtain ⟨r, hrE, hsr, hrt⟩ := he
      have hf : (E ∩ Set.Ioo s t).Finite := hEf.subset Set.inter_subset_left
      have h₁ : E ∩ Set.Ioo s r ⊂ E ∩ Set.Ioo s t :=
        Set.ssubset_iff_subset_ne.mpr ⟨fun z hz => ⟨hz.1, hz.2.1, hz.2.2.trans hrt⟩,
          fun he => (lt_irrefl r) ((he.symm ▸ (show r ∈ E ∩ Set.Ioo s t from
            ⟨hrE, hsr, hrt⟩)).2.2)⟩
      have h₂ : E ∩ Set.Ioo r t ⊂ E ∩ Set.Ioo s t :=
        Set.ssubset_iff_subset_ne.mpr ⟨fun z hz => ⟨hz.1, hsr.trans hz.2.1, hz.2.2⟩,
          fun he => (lt_irrefl r) ((he.symm ▸ (show r ∈ E ∩ Set.Ioo s t from
            ⟨hrE, hsr, hrt⟩)).2.1)⟩
      have hm₁ := ih _ (hn ▸ Set.ncard_lt_ncard h₁ hf) hs0 hsr.le (hrt.trans ht1) rfl
      have hm₂ := ih _ (hn ▸ Set.ncard_lt_ncard h₂ hf) (hs0.trans hsr) hrt.le ht1 rfl
      linarith
    · have hsub : Set.Icc s t ⊆ Set.Ioo (0 : ℝ) 1 :=
        fun z hz => ⟨hs0.trans_le hz.1, hz.2.trans_lt ht1⟩
      have hv (r : ℝ) (hr : r ∈ interior (Set.Icc s t)) : ∃ d ≤ 6, HasDerivAt g d r := by
        rw [interior_Icc] at hr
        exact hder r (hsub ⟨hr.1.le, hr.2.le⟩) (fun h => he ⟨r, h, hr⟩)
      exact (convex_Icc s t).image_sub_le_mul_sub_of_deriv_le
        (hcont.mono hsub) (fun r hr => ((hv r hr).choose_spec.2).differentiableAt.differentiableWithinAt)
        (fun r hr => by
          obtain ⟨d, hd, h⟩ := hv r hr
          exact h.deriv ▸ hd)
        s ⟨le_rfl, hst⟩ t ⟨hst, le_rfl⟩ hst

-- The planar classification and endpoint limit specialize the arguments in MRZCoreClosure.lean.
-- Their variational inputs here are the concrete corner exclusion and the NE comparison.
private theorem original_corner_exclusion
    (M : Ch2OriginalModel) {a : ℝ} (ha : 0 < a) {c b₁ b₂ : ℝ × ℝ}
    (hc : IsCornerCutoffChord (M.v a) c b₁ b₂) :
    False := by
  obtain ⟨hL, hv, _, he, hr⟩ := derived_corner_variational_identity M ha hc
  obtain ⟨k, hk⟩ := hr (by linarith)
  obtain ⟨_, _, hne, _, ⟨c₀, p, _, hcontact⟩, _⟩ := hc
  have hm : (1 / 2 : ℝ) • b₁ + (1 / 2 : ℝ) • b₂ ∈ segment ℝ b₁ b₂ :=
    ⟨1 / 2, 1 / 2, by norm_num, by norm_num, by norm_num, rfl⟩
  have h₁ := left_mem_segment ℝ b₁ b₂
  have h₂ := right_mem_segment ℝ b₁ b₂
  apply (corner_triangle_quadratic_exclusion a c hne (hk _ h₁) (hk _ h₂) (hk _ hm)).2
  rw [← hcontact] at h₁ h₂ hm
  rw [hm.2, h₁.2, h₂.2]
  simp only [Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
  ring

private theorem original_paid_chord_classification
    (M : Ch2OriginalModel) {a c₀ : ℝ} {p : ℝ × ℝ} (ha : 0 < a)
    (hchord : IsPaidTwoEndedChordAt (M.v a) c₀ p) :
    ∃ S ∈ Set.Ioo (0 : ℝ) 1, ∃ q : ℝ,
      0 < q ∧ p = (q, q) ∧ 0 < c₀ + q * S ∧
      affineContactSet (M.v a) c₀ p = swChord S ∧
      HasPaidSWChordAt (M.v a) S := by
  obtain ⟨hp, hs, hpaid, ⟨x, d, hd, hline⟩, ⟨w, hw⟩, b, hb, e, he, hbe⟩ := hchord
  obtain ⟨hseg, hfull⟩ :=
    paid_chord_contact_eq_segment_and_line_inter (M.hConv a ha) hs hd hline hw hb he hbe
  let C := affineContactSet (M.v a) c₀ p
  change C = segment ℝ b e at hseg
  have hcv : Convex ℝ C := hseg ▸ convex_segment b e
  obtain ⟨δ, hδ, hz⟩ := M.hZeroDiagNbhd a ha
  have horigin : (0, 0) ∉ C := fun h => (hpaid _ h).ne' (hz 0 ⟨le_rfl, hδ.1.le⟩)
  have exclude {c u v : ℝ × ℝ}
      (hu : u ∈ C ∩ unitBoundary) (hv : v ∈ C ∩ unitBoundary) (hne : u ≠ v)
      (hg : (c = (0, 1) ∧ ∃ α β : ℝ, β ∈ Set.Ioo 0 1 ∧ α ∈ Set.Ioc 0 1 ∧
          u = (0, β) ∧ v = (α, 1)) ∨
        (c = (1, 0) ∧ ∃ α β : ℝ, β ∈ Set.Ioo 0 1 ∧ α ∈ Set.Ioc 0 1 ∧
          u = (β, 0) ∧ v = (1, α)) ∨
        (c = (1, 1) ∧ ∃ α β : ℝ, α ∈ Set.Ico 0 1 ∧ β ∈ Set.Ico 0 1 ∧
          u = (α, 1) ∧ v = (1, β))) : False := by
    have h := (paid_chord_contact_eq_segment_and_line_inter
      (M.hConv a ha) hs hd hline hw hu hv hne).1
    exact original_corner_exclusion M ha
      ⟨hu.2, hv.2, hne, h ▸ hpaid, ⟨c₀, p, hs, h⟩, hg⟩
  have hwSeg : w ∈ segment ℝ b e := hseg ▸ hw.1
  have noSame (f : (ℝ × ℝ) → ℝ)
      (hf : ∀ (u v : ℝ × ℝ) (s t : ℝ), f (s • u + t • v) = s * f u + t * f v)
      {k : ℝ} (h₁ : f b = k) (h₂ : f e = k) : f w = k := by
    obtain ⟨s, t, _, _, hst, rfl⟩ := hwSeg
    rw [hf, h₁, h₂, ← add_mul, hst, one_mul]
  have noX {k : ℝ} (h₁ : b.1 = k) (h₂ : e.1 = k) : w.1 = k :=
    noSame Prod.fst (by intros; rfl) h₁ h₂
  have noY {k : ℝ} (h₁ : b.2 = k) (h₂ : e.2 = k) : w.2 = k :=
    noSame Prod.snd (by intros; rfl) h₁ h₂
  have cross (z : ℝ × ℝ) (hz' : z ∈ C)
      (hopp : (w.1-w.2 < 0 ∧ 0 < z.1-z.2) ∨ (0 < w.1-w.2 ∧ z.1-z.2 < 0)) :
      ∃ t ∈ Set.Ioo (0 : ℝ) 1, (t,t) ∈ C := by
    let r := (w.1-w.2) / ((w.1-w.2) - (z.1-z.2))
    have hr : 0 < r ∧ r < 1 := by
      rcases hopp with ⟨h₁,h₂⟩ | ⟨h₁,h₂⟩
      · have hd' : (w.1-w.2) - (z.1-z.2) < 0 := by linarith
        exact ⟨div_pos_of_neg_of_neg h₁ hd', (div_lt_iff_of_neg hd').mpr (by linarith)⟩
      · have hd' : 0 < (w.1-w.2) - (z.1-z.2) := by linarith
        exact ⟨div_pos h₁ hd', (div_lt_iff₀ hd').mpr (by linarith)⟩
    let m : ℝ × ℝ := (1-r) • w + r • z
    have hm : m ∈ C := hcv hw.1 hz' (by linarith [hr.2]) hr.1.le (by ring)
    have heq : m.1 = m.2 := by
      have hd' : (w.1-w.2) - (z.1-z.2) ≠ 0 := by rcases hopp with ⟨_,_⟩ | ⟨_,_⟩ <;> linarith
      dsimp [m, r]
      field_simp
      ring
    have hmon : 0 < m.1 ∧ m.1 < 1 := by
      have hw' := hw.2.1
      have hz'' := hz'.1.1
      have hs' : 0 < 1-r := sub_pos.mpr hr.2
      have hlo := mul_pos hs' hw'.1
      have hhi := mul_pos hs' (sub_pos.mpr hw'.2)
      have hzl := mul_nonneg hr.1.le hz''.1
      have hzu := mul_nonneg hr.1.le (sub_nonneg.mpr hz''.2)
      change 0 < (1-r)*w.1+r*z.1 ∧ (1-r)*w.1+r*z.1 < 1
      constructor <;> linarith
    exact ⟨m.1, hmon, (Prod.ext rfl heq : (m.1,m.1) = m) ▸ hm⟩
  -- If there is no interior diagonal contact, the interior point determines
  -- the side of the diagonal containing the entire chord.
  have hdiag : ∃ t ∈ Set.Ioo (0 : ℝ) 1, (t,t) ∈ C := by
    by_contra! hn
    have hne : w.1 ≠ w.2 := fun h =>
      hn w.1 hw.2.1 ((Prod.ext rfl h.symm : w = (w.1,w.1)) ▸ hw.1)
    have edge (z : ℝ × ℝ) (hz' : z ∈ unitBoundary) :
        z.1 = 0 ∨ z.2 = 0 ∨ z.1 = 1 ∨ z.2 = 1 := by
      by_contra! h
      exact hz'.2 ⟨⟨lt_of_le_of_ne hz'.1.1.1 h.1.symm, lt_of_le_of_ne hz'.1.1.2 h.2.2.1⟩,
        ⟨lt_of_le_of_ne hz'.1.2.1 h.2.1.symm, lt_of_le_of_ne hz'.1.2.2 h.2.2.2⟩⟩
    have above (z : ℝ × ℝ) (hz' : z ∈ C ∩ unitBoundary) (hle : z.1 ≤ z.2) :
        z.1 = 0 ∨ z.2 = 1 := by
      rcases edge z hz'.2 with h | h | h | h
      · exact Or.inl h
      · exact Or.inl (by linarith [hz'.2.1.1.1])
      · exact Or.inr (by linarith [hz'.2.1.2.2])
      · exact Or.inr h
    have below (z : ℝ × ℝ) (hz' : z ∈ C ∩ unitBoundary) (hle : z.2 ≤ z.1) :
        z.2 = 0 ∨ z.1 = 1 := by
      rcases edge z hz'.2 with h | h | h | h
      · exact Or.inl (by linarith [hz'.2.1.2.1])
      · exact Or.inl h
      · exact Or.inr h
      · exact Or.inr (by linarith [hz'.2.1.1.2])
    have nw {u v : ℝ × ℝ} (hu : u ∈ C ∩ unitBoundary) (hv : v ∈ C ∩ unitBoundary)
        (hne' : u ≠ v) (hx : u.1 = 0) (hy : v.2 = 1)
        (hx' : v.1 ≠ 0) (hy' : u.2 ≠ 1) : False := by
      have hp' : u.2 ≠ 0 := fun he => horigin ((Prod.ext hx he : u = (0, 0)) ▸ hu.1)
      exact exclude hu hv hne' (Or.inl ⟨rfl, v.1, u.2,
        ⟨lt_of_le_of_ne hu.2.1.2.1 hp'.symm, lt_of_le_of_ne hu.2.1.2.2 hy'⟩,
        ⟨lt_of_le_of_ne hv.2.1.1.1 hx'.symm, hv.2.1.1.2⟩,
        Prod.ext hx rfl, Prod.ext rfl hy⟩)
    have se {u v : ℝ × ℝ} (hu : u ∈ C ∩ unitBoundary) (hv : v ∈ C ∩ unitBoundary)
        (hne' : u ≠ v) (hx : u.2 = 0) (hy : v.1 = 1)
        (hx' : v.2 ≠ 0) (hy' : u.1 ≠ 1) : False := by
      have hp' : u.1 ≠ 0 := fun he => horigin ((Prod.ext he hx : u = (0, 0)) ▸ hu.1)
      exact exclude hu hv hne' (Or.inr (Or.inl ⟨rfl, v.2, u.1,
        ⟨lt_of_le_of_ne hu.2.1.1.1 hp'.symm, lt_of_le_of_ne hu.2.1.1.2 hy'⟩,
        ⟨lt_of_le_of_ne hv.2.1.2.1 hx'.symm, hv.2.1.2.2⟩,
        Prod.ext rfl hx, Prod.ext hy rfl⟩))
    rcases lt_or_gt_of_ne hne with hneg | hpos
    · have hle (z : ℝ × ℝ) (hz : z ∈ C) : z.1 ≤ z.2 := by
        by_contra! hh
        obtain ⟨t, ht, hc⟩ := cross z hz (Or.inl ⟨sub_neg.mpr hneg, sub_pos.mpr hh⟩)
        exact hn t ht hc
      rcases above b hb (hle b hb.1) with h₁|h₁ <;> rcases above e he (hle e he.1) with h₂|h₂
      · exact hw.2.1.1.ne' (noX h₁ h₂)
      · exact nw hb he hbe h₁ h₂ (fun h => hw.2.1.1.ne' (noX h₁ h))
          (fun h => hw.2.2.2.ne (noY h h₂))
      · exact nw he hb hbe.symm h₂ h₁ (fun h => hw.2.1.1.ne' (noX h h₂))
          (fun h => hw.2.2.2.ne (noY h₁ h))
      · exact hw.2.2.2.ne (noY h₁ h₂)
    · have hle (z : ℝ × ℝ) (hz : z ∈ C) : z.2 ≤ z.1 := by
        by_contra! hh
        obtain ⟨t, ht, hc⟩ := cross z hz (Or.inr ⟨sub_pos.mpr hpos, sub_neg.mpr hh⟩)
        exact hn t ht hc
      rcases below b hb (hle b hb.1) with h₁|h₁ <;> rcases below e he (hle e he.1) with h₂|h₂
      · exact hw.2.2.1.ne' (noY h₁ h₂)
      · exact se hb he hbe h₁ h₂ (fun h => hw.2.2.1.ne' (noY h₁ h))
          (fun h => hw.2.1.2.ne (noX h h₂))
      · exact se he hb hbe.symm h₂ h₁ (fun h => hw.2.2.1.ne' (noY h h₂))
          (fun h => hw.2.1.2.ne (noX h₁ h))
      · exact hw.2.1.2.ne (noX h₁ h₂)
  obtain ⟨t, ht, htC⟩ := hdiag
  let q := fderiv ℝ (M.v a) (t,t) (1,0)
  have hsym := symmetric_diag_fderiv_and_supporting_slope
    (M.hConv a ha) (M.hSymm a ha) ht (M.hDiagDiff a ha t ht)
  have hpq : p = (q,q) := hsym.2.2.2.2 _ _ hs htC
  have hq : 0 < q := by
    have hq0 : q ≠ 0 := fun h => hp (by simp [hpq, h])
    have hbase : (t,t) ∈ unitClosedSquare := htC.1
    have hc : (0,0) ∈ unitClosedSquare := ⟨⟨le_rfl, zero_le_one⟩, ⟨le_rfl, zero_le_one⟩⟩
    have hm := M.hMono a ha (0,0) (t,t) hc hbase ht.1.le ht.1.le
    have hh := hsym.2.2.2.1 _ hc
    change M.v a (t,t) + q * (0-t) + q * (0-t) ≤ M.v a (0,0) at hh
    by_contra! h
    have := mul_neg_of_neg_of_pos (lt_of_le_of_ne h hq0) ht.1
    nlinarith
  have hswap (y : ℝ × ℝ) (hy : y ∈ C) : (y.2,y.1) ∈ C := by
    refine ⟨⟨hy.1.2, hy.1.1⟩, ?_⟩
    rw [hpq]
    have hh := hy.2
    rw [hpq] at hh
    rw [M.hSymm a ha y hy.1, hh]
    dsimp
    ring
  have hoff : ∃ y ∈ C, y.1 ≠ y.2 := by
    by_contra! hn
    have corner (y : ℝ × ℝ) (hy : y ∈ C ∩ unitBoundary) : y = (1,1) := by
      have h := hn y hy.1
      have hpos : 0 < y.1 := by
        by_contra! hn'
        have hy0 : y = (0, 0) := by
          apply Prod.ext
          · exact le_antisymm hn' hy.2.1.1.1
          · change y.2 = 0
            rw [← h]
            exact le_antisymm hn' hy.2.1.1.1
        exact horigin (hy0 ▸ hy.1)
      have ht' : y.1 = 1 := by
        by_contra hn'
        have hlt := lt_of_le_of_ne hy.2.1.1.2 hn'
        exact hy.2.2 ⟨⟨hpos,hlt⟩,⟨by linarith,by linarith⟩⟩
      exact Prod.ext ht' (by linarith)
    exact hbe ((corner b hb).trans (corner e he).symm)
  obtain ⟨y, hy, hyne⟩ := hoff
  obtain ⟨u, hu⟩ := hline _ hy
  obtain ⟨v, hv⟩ := hline _ (hswap y hy)
  have hdelta : (u-v)*d.1 = y.1-y.2 := by
    have h₁ := congrArg Prod.fst hu
    have h₂ := congrArg Prod.fst hv
    change y.1 = x.1 + u*d.1 at h₁
    change y.2 = x.1 + v*d.1 at h₂
    linarith [show (u-v)*d.1 = u*d.1-v*d.1 by ring]
  have hdu : u-v ≠ 0 := by
    intro h
    simp [h] at hdelta
    exact hyne (sub_eq_zero.mp hdelta.symm)
  have hd₁ : d.1 ≠ 0 := by
    intro h
    simp [h] at hdelta
    exact hyne (sub_eq_zero.mp hdelta.symm)
  -- The two reflected contacts have the same coordinate sum, so the line
  -- through them has constant coordinate sum.
  have hdSum : d.1 + d.2 = 0 := by
    have h₁ : y.1+y.2 = x.1+x.2 + u*(d.1+d.2) := by
      conv_lhs => rw [hu]
      dsimp
      ring
    have h₂ : y.2+y.1 = x.1+x.2 + v*(d.1+d.2) := by
      conv_lhs => rw [← show ((y.2,y.1) : ℝ × ℝ).1 = y.2 from rfl,
        ← show ((y.2,y.1) : ℝ × ℝ).2 = y.1 from rfl, hv]
      dsimp
      ring
    exact (mul_eq_zero.mp (show (u-v)*(d.1+d.2) = 0 by linarith
      [show (u-v)*(d.1+d.2) = u*(d.1+d.2)-v*(d.1+d.2) by ring])).resolve_left hdu
  let S := x.1+x.2
  have hC : C = swChord S := by
    change affineContactSet (M.v a) c₀ p = swChord S
    rw [hfull]
    ext z
    change (z ∈ unitClosedSquare ∧ ∃ r : ℝ, z = x + r • d) ↔
      z ∈ unitClosedSquare ∧ z.1 + z.2 = S
    constructor
    · rintro ⟨hz,r,rfl⟩
      exact ⟨hz, by change x.1+r*d.1+(x.2+r*d.2) = x.1+x.2; linear_combination r * hdSum⟩
    · rintro ⟨hz, hz'⟩
      refine ⟨hz, (z.1-x.1)/d.1, ?_⟩
      have h₁ : z.1 = x.1+(z.1-x.1)/d.1*d.1 := by field_simp; ring
      have h₂ : z.2 = x.2+(z.1-x.1)/d.1*d.2 := by
        change z.1+z.2=x.1+x.2 at hz'
        linarith [h₁, show (z.1-x.1)/d.1*d.1+(z.1-x.1)/d.1*d.2 = 0 by
          rw [← mul_add, hdSum, mul_zero]]
      exact Prod.ext h₁ h₂
  have hSt : 2*t = S := by
    have h := (hC ▸ htC).2
    change t+t = S at h
    linarith
  have hS : S ∈ Set.Ioo (0 : ℝ) 1 := by
    refine ⟨by linarith [ht.1], ?_⟩
    by_contra! h
    have hS' : S-1 ∈ Set.Ico (0 : ℝ) 1 := ⟨by linarith, by linarith [ht.2]⟩
    have hU : (S-1,1) ∈ C ∩ unitBoundary := by
      have hsq : (S-1,1) ∈ unitClosedSquare := ⟨⟨hS'.1,hS'.2.le⟩,⟨zero_le_one,le_rfl⟩⟩
      exact ⟨hC.symm ▸ (show (S-1,1) ∈ swChord S from ⟨hsq, by dsimp [coordSum]; ring⟩),
        hsq, fun ho => lt_irrefl _ ho.2.2⟩
    have hV : (1,S-1) ∈ C ∩ unitBoundary := by
      exact ⟨hswap _ hU.1, ⟨hU.2.1.2,hU.2.1.1⟩, fun ho => lt_irrefl _ ho.1.2⟩
    exact exclude hU hV (fun he => hS'.2.ne (congrArg Prod.fst he))
      (Or.inr (Or.inr ⟨rfl, S-1, S-1, hS', hS', rfl, rfl⟩))
  have hvpos := hpaid _ htC
  have heq := htC.2
  rw [hpq] at heq
  have hpos : 0 < c₀ + q*S := by
    change M.v a (t,t) = c₀ + q*t + q*t at heq
    nlinarith [congrArg (fun x : ℝ => q*x) hSt]
  exact ⟨S, hS, q, hq, hpq, hpos, hC, hS, c₀, q, hq, hpos, hpq ▸ hs, hpq ▸ hC⟩

private theorem original_large_parameter_chord
    (M : Ch2OriginalModel) {a : ℝ} (ha : 2 ≤ a) :
    HasPaidTwoEndedChord (M.v a) := by
  by_contra hno
  have ha0 : 0 < a := by linarith
  let q (t : ℝ) := fderiv ℝ (M.v a) (t,t) (1,0)
  have hd (t : ℝ) (ht : t ∈ Set.Ioo (0 : ℝ) 1) :=
    symmetric_diag_fderiv_and_supporting_slope
      (M.hConv a ha0) (M.hSymm a ha0) ht (M.hDiagDiff a ha0 t ht)
  have hd' (t : ℝ) (ht : t ∈ Set.Ioo (0 : ℝ) 1) :
      HasDerivAt (fun s : ℝ => M.v a (s,s)) (2*q t) t := (hd t ht).2.2.1
  have hsup (t : ℝ) (ht : t ∈ Set.Ioo (0 : ℝ) 1) (y : ℝ × ℝ) (hy : y ∈ unitClosedSquare) :
      M.v a (t,t) + q t*(y.1-t) + q t*(y.2-t) ≤ M.v a y := (hd t ht).2.2.2.1 y hy
  have sq {t : ℝ} (ht : t ∈ Set.Ioo (0 : ℝ) 1) : (t,t) ∈ unitClosedSquare :=
    ⟨⟨ht.1.le,ht.2.le⟩,⟨ht.1.le,ht.2.le⟩⟩
  have hmono : MonotoneOn q (Set.Ioo 0 1) := by
    intro s hs t ht hst
    rcases hst.eq_or_lt with rfl | hst
    · exact le_rfl
    have h₁ := hsup s hs (t,t) (sq ht)
    have h₂ := hsup t ht (s,s) (sq hs)
    change M.v a (s,s) + q s*(t-s) + q s*(t-s) ≤ M.v a (t,t) at h₁
    change M.v a (t,t) + q t*(s-t) + q t*(s-t) ≤ M.v a (s,s) at h₂
    by_contra! h
    nlinarith [mul_pos (sub_pos.mpr h) (sub_pos.mpr hst)]
  obtain ⟨δ, hδ, hz⟩ := M.hZeroDiagNbhd a ha0
  let s := δ/2
  have hs : s ∈ Set.Ioo (0 : ℝ) 1 := ⟨by dsimp [s]; linarith [hδ.1],
    by dsimp [s]; linarith [hδ.2]⟩
  have hsδ : s < δ := by dsimp [s]; linarith [hδ.1]
  have hconst : HasDerivAt (fun t : ℝ => M.v a (t,t)) 0 s := by
    apply (hasDerivAt_const s (0 : ℝ)).congr_of_eventuallyEq
    filter_upwards [isOpen_Ioo.mem_nhds (show s ∈ Set.Ioo 0 δ from ⟨hs.1,hsδ⟩)] with t ht
    exact hz t ⟨ht.1.le,ht.2.le⟩
  have hq₀ : q s = 0 := by linarith [(hd' s hs).unique hconst]
  let t (n : ℕ) : ℝ := 1 - 1 / ((n : ℝ) + 2)
  have ht (n : ℕ) : t n ∈ Set.Ioo (0 : ℝ) 1 := by
    have hn : 0 ≤ (n : ℝ) := Nat.cast_nonneg n
    have hp : 0 < (n : ℝ)+2 := by linarith
    have hl : 1 / ((n : ℝ)+2) < 1 := (div_lt_iff₀ hp).mpr (by linarith)
    exact ⟨sub_pos.mpr hl, sub_lt_self _ (div_pos zero_lt_one hp)⟩
  have htmono : Monotone t := by
    intro m n hmn
    exact sub_le_sub_left (one_div_le_one_div_of_le (by positivity)
      (by gcongr)) _
  have hb (n : ℕ) : q (t n) ≤ 3*(1-s) := by
    by_cases h : s ≤ t n
    · have hb' := derived_diagSecondDerivBound M ha0 hno hs.1 h (ht n).2
      rw [(hd (t n) (ht n)).2.1, (hd s hs).2.1] at hb'
      change 2*q (t n) - 2*q s ≤ 6*(t n-s) at hb'
      linarith [(ht n).2]
    · have := hmono (ht n) hs (le_of_not_ge h)
      linarith [hs.2]
  let p := sSup (Set.range fun n => q (t n))
  have hbd : BddAbove (Set.range fun n => q (t n)) := ⟨_, Set.forall_mem_range.mpr hb⟩
  have hp : p ∈ Set.Icc 0 (3*(1-s)) := by
    refine ⟨?_, csSup_le (Set.range_nonempty _) (Set.forall_mem_range.mpr hb)⟩
    have hs₀ : s ≤ t 0 := by
      norm_num [s, t]
      linarith [hδ.2]
    calc
      0 = q s := hq₀.symm
      _ ≤ q (t 0) := hmono hs (ht 0) hs₀
      _ ≤ p := le_csSup hbd ⟨0, rfl⟩
  have hqp : Filter.Tendsto (fun n => q (t n)) Filter.atTop (nhds p) := by
    rw [show p = ⨆ n, q (t n) from sSup_range]
    exact tendsto_atTop_ciSup (fun m n hm => hmono (ht m) (ht n) (htmono hm)) hbd
  have htlim : Filter.Tendsto t Filter.atTop (nhds 1) := by
    have hlim : Filter.Tendsto (fun n : ℕ => 1 / ((n : ℝ)+2)) Filter.atTop (nhds 0) := by
      simpa [Function.comp_def, Nat.cast_add, add_assoc, one_add_one_eq_two] using
        ((tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).comp (Filter.tendsto_add_atTop_nat 1))
    simpa [t] using tendsto_const_nhds.sub hlim
  have hcorner : (1,1) ∈ unitClosedSquare :=
    ⟨⟨zero_le_one, le_rfl⟩,⟨zero_le_one, le_rfl⟩⟩
  have hvlim : Filter.Tendsto (fun n => M.v a (t n,t n)) Filter.atTop (nhds (M.v a (1,1))) :=
    ((M.hCont a ha0) (1,1) hcorner).tendsto.comp
      (tendsto_nhdsWithin_iff.mpr ⟨htlim.prodMk_nhds htlim,
        Filter.Eventually.of_forall (fun n => sq (ht n))⟩)
  let h := M.v a (1,1) - 2*p
  have hplane : IsSupportingAffine (M.v a) h (p,p) := by
    intro y hy
    have hlim : Filter.Tendsto
        (fun n => M.v a (t n,t n) + q (t n) * (y.1 - t n) + q (t n) * (y.2 - t n))
        Filter.atTop (nhds (M.v a (1,1) + p * (y.1 - 1) + p * (y.2 - 1))) :=
      (hvlim.add (hqp.mul (tendsto_const_nhds.sub htlim))).add
        (hqp.mul (tendsto_const_nhds.sub htlim))
    have he : M.v a (1,1) + p*(y.1-1) + p*(y.2-1) ≤ M.v a y :=
      le_of_tendsto' hlim (fun n => hsup (t n) (ht n) y hy)
    change h + p*y.1 + p*y.2 ≤ M.v a y
    dsimp [h]
    linarith
  have hlow := (derived_small_barrier_and_ne_slope_of_rochet_chone M).2 a h p ha0 hplane (by dsimp [h]; ring)
  linarith [hs.1, hp.2]

/-- Main Ch. 2 Unique Critical Threshold Theorem grounded directly on `Ch2OriginalModel`
with real 2D `J := rochetChoneJ` (assembling `Ch2VariationalModel` directly without `hCutMassBalance`,
`hDiagSecondDerivBound`, abstract `J`, or any of the 5 variational-split assumptions). -/
theorem unique_critical_threshold_of_rochet_chone (M : Ch2OriginalModel) :
    let SStar := sSup (paidSWChordSums M.v)
    let aStar := kappa SStar
    0 < SStar ∧ SStar < Real.sqrt (2 / 3) ∧
    (2949 / 100000 : ℝ) < aStar ∧ aStar < 2 ∧
    paidChordParams M.v = Set.Ioi aStar ∧
    (∀ a' : ℝ, paidChordParams M.v = Set.Ioi a' → a' = aStar) ∧
    (∀ a ∈ Set.Ioc (0 : ℝ) aStar, ¬ HasPaidTwoEndedChord (M.v a)) ∧
    {y ∈ unitClosedSquare | M.v aStar y = 0} = swTriangle SStar := by
  have hclassify (a : ℝ) (ha : 0 < a) (hc : HasPaidTwoEndedChord (M.v a)) :
      ∃ S, HasPaidSWChordAt (M.v a) S := by
    obtain ⟨c, p, hc⟩ := hc
    obtain ⟨S, _, q, _, _, _, _, hS⟩ :=
      original_paid_chord_classification M (c₀ := c) (p := p) ha hc
    exact ⟨S, hS⟩
  let N : Ch2VariationalModel :=
    { v := M.v
      hConv := M.hConv
      hCont := M.hCont
      hNoPaid2DFace := M.hNoPaid2DFace
      hClassify := hclassify
      hSWChordSlope := fun _ _ ha hc => by
        obtain ⟨hS, hκ, _⟩ := derived_inner_triangle_uniqueness_of_rochet_chone M ha hc
        exact ⟨hS, hκ⟩
      hInnerEq := fun _ _ ha hc _ =>
        (derived_inner_triangle_uniqueness_of_rochet_chone M ha hc).2.2.2.2.2
      hContinue := fun _ _ _ ha hc _ hkb =>
        (derived_exact_continuation_minimality_of_rochet_chone M ha hc hkb).2.2.2.2.2.2
      hLargeParam := fun _ ha => original_large_parameter_chord M ha
      hSmallBarrier := fun a ha ha₂ hc => by
        obtain ⟨S, hS⟩ := hclassify a ha hc
        obtain ⟨_, hκ, _, _, _, hinner, _⟩ :=
          derived_inner_triangle_uniqueness_of_rochet_chone M ha hS
        have hcut := cutoff_lt_of_kappa_lt ha.le hS.1.1 hκ
        let s := exclCutoff a
        have hs0 := (exclCutoff_spec_and_kappa_inv ha.le).1
        have hsq : (s, 0) ∈ unitClosedSquare :=
          ⟨⟨hs0.le, (hcut.trans hS.1.2).le⟩, ⟨le_rfl, zero_le_one⟩⟩
        have hz : M.v a (s, 0) = 0 := by
          rw [hinner _ ⟨hsq, by simpa [coordSum, s] using hcut.le⟩]
          simp [coordSum, s, innerProfile]
        have hle := ((derived_small_barrier_and_ne_slope_of_rochet_chone M).1 a ha ha₂).2.2
          (s,0) hsq
        have hB := (smallBarrierH_convex_deriv_and_flux ha.le ha₂.le).2.2.2.2.2.2.2.2.2
        change smallBarrierH a (s, 0) = lowerBarrierB a at hB
        rwa [hB, hz] at hle }
  obtain ⟨h₁, h₂, h₃, h₄, h₅, h₆, h₇⟩ := unique_critical_threshold N
  exact ⟨h₁, h₂, h₃, h₄, h₅, h₆, h₇, critical_zeroSet_eq_swTriangle N⟩

end F06FormalEconLab.Ch2
