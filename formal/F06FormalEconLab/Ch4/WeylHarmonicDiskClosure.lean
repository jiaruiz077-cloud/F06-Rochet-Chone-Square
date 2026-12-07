import F06FormalEconLab.Ch4.NortheastPoissonDiskClosure
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import Mathlib.Analysis.Calculus.BumpFunction.Convolution
import Mathlib.Analysis.Complex.Harmonic.Poisson
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Analysis.InnerProductSpace.Harmonic.Constructions
import Mathlib.Topology.TietzeExtension

namespace F06FormalEconLab.Ch4

open Complex ContinuousLinearMap Filter Function InnerProductSpace Laplacian MeasureTheory Metric Set
open scoped ComplexConjugate ContDiff Convolution Topology
open F06FormalEconLab.Ch2

/-- Distributional harmonicity tested against smooth functions supported strictly inside the disk. -/
def WeakHarmonicOnDisk (H : ℂ → ℝ) (R : ℝ) : Prop :=
  ∀ φ : ℂ → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ →
    tsupport φ ⊆ ball 0 R → ∫ z, H z * Δ φ z = 0

private noncomputable def mollifierBump (ε : ℝ) (hε : 0 < ε) : ContDiffBump (0 : ℂ) :=
  ⟨ε / 2, ε, half_pos hε, half_lt_self hε⟩

private lemma laplacian_const_sub (φ : ℂ → ℝ) (hφ : ContDiff ℝ ∞ φ) (x y : ℂ) :
    Δ (fun z ↦ φ (x - z)) y = Δ φ (x - y) := by
  let L : ℂ →L[ℝ] ℂ := -ContinuousLinearMap.id ℝ ℂ
  have heq : (fun z ↦ φ (x - z)) = (fun z ↦ φ (x + z)) ∘ L := by
    ext z
    simp [L, sub_eq_add_neg]
  have hφ' : ContDiff ℝ ∞ (fun z ↦ φ (x + z)) := by fun_prop
  rw [laplacian_eq_iteratedFDeriv_complexPlane, heq]
  dsimp only
  rw [L.iteratedFDeriv_comp_right hφ' y (i := 2) (by simp)]
  rw [laplacian_eq_iteratedFDeriv_complexPlane]
  simp [L, iteratedFDeriv_comp_add_left, sub_eq_add_neg, iteratedFDeriv_two_apply]

private lemma directional_convolution {H η : ℂ → ℝ} (hH : LocallyIntegrable H volume)
    (hη : ContDiff ℝ 1 η) (hs : HasCompactSupport η) (e : ℂ) :
    (fun x ↦ fderiv ℝ (H ⋆[lsmul ℝ ℝ, volume] η) x e) =
      H ⋆[lsmul ℝ ℝ, volume] (fun x ↦ fderiv ℝ η x e) := by
  funext x
  rw [(hs.hasFDerivAt_convolution_right (lsmul ℝ ℝ) hH hη x).fderiv]
  exact convolution_precompR_apply _ hH (hs.fderiv ℝ) (hη.continuous_fderiv one_ne_zero) x e

private lemma directional_fderiv {f : ℂ → ℝ} (hf : ContDiff ℝ 2 f) (x e : ℂ) :
    fderiv ℝ (fun y ↦ fderiv ℝ f y e) x e = fderiv ℝ (fderiv ℝ f) x e e := by
  rw [fderiv_clm_apply (by fun_prop) (by fun_prop)]
  simp

private lemma smooth_directional {η : ℂ → ℝ} {m : WithTop ℕ∞} (e : ℂ)
    (hη : ContDiff ℝ (m + 1) η) : ContDiff ℝ m (fun y ↦ fderiv ℝ η y e) := by
  have hd : ContDiff ℝ m (fderiv ℝ η) := hη.fderiv_right le_rfl
  exact hd.clm_apply contDiff_const

private lemma compact_directional {η : ℂ → ℝ} (hs : HasCompactSupport η) (e : ℂ) :
    HasCompactSupport (fun y ↦ fderiv ℝ η y e) :=
  (hs.fderiv ℝ).comp_left (g := fun l : ℂ →L[ℝ] ℝ ↦ l e) (by simp)

private lemma second_directional_convolution {H η : ℂ → ℝ} (hH : LocallyIntegrable H volume)
    (hη : ContDiff ℝ 2 η) (hs : HasCompactSupport η) (x e : ℂ) :
    fderiv ℝ (fderiv ℝ (H ⋆[lsmul ℝ ℝ, volume] η)) x e e =
      ∫ y, H y * fderiv ℝ (fderiv ℝ η) (x - y) e e := by
  have hη₁ : ContDiff ℝ 1 η := hη.of_le one_le_two
  have hdir : ContDiff ℝ 1 (fun y ↦ fderiv ℝ η y e) := smooth_directional e hη
  have hsmooth := hs.contDiff_convolution_right (lsmul ℝ ℝ) hH hη
  rw [← directional_fderiv hsmooth, directional_convolution hH hη₁ hs]
  rw [congrFun (directional_convolution hH hdir (compact_directional hs e) e) x, convolution_def]
  simp only [lsmul_apply, smul_eq_mul, directional_fderiv hη]

private lemma integrable_second_directional {H η : ℂ → ℝ} (hH : LocallyIntegrable H volume)
    (hη : ContDiff ℝ 2 η) (hs : HasCompactSupport η) (x e : ℂ) :
    Integrable (fun y ↦ H y * fderiv ℝ (fderiv ℝ η) (x - y) e e) := by
  simp_rw [← directional_fderiv hη _ e]
  have hdir : ContDiff ℝ 1 (fun y ↦ fderiv ℝ η y e) := smooth_directional e hη
  have hd : Continuous (fun y ↦ fderiv ℝ (fun y ↦ fderiv ℝ η y e) y e) :=
    (smooth_directional (m := 0) e hdir).continuous
  exact (compact_directional (compact_directional hs e) e).convolutionExists_right
    (lsmul ℝ ℝ) hH hd x

private lemma laplacian_convolution {H η : ℂ → ℝ} (hH : LocallyIntegrable H volume)
    (hη : ContDiff ℝ ∞ η) (hs : HasCompactSupport η) (x : ℂ) :
    Δ (H ⋆[lsmul ℝ ℝ, volume] η) x = ∫ y, H y * Δ η (x - y) := by
  have hη₂ : ContDiff ℝ 2 η := hη.of_le (by simp)
  simp only [laplacian_eq_iteratedFDeriv_complexPlane, iteratedFDeriv_two_apply, Fin.isValue,
    Matrix.cons_val_zero, Matrix.cons_val_one]
  rw [second_directional_convolution hH hη₂ hs x 1, second_directional_convolution hH hη₂ hs x I,
    ← integral_add (integrable_second_directional hH hη₂ hs x 1)
      (integrable_second_directional hH hη₂ hs x I)]
  simp only [mul_add]

private lemma mollifier_harmonic {H : ℂ → ℝ} {R ε : ℝ} (hε : 0 < ε)
    (hH : LocallyIntegrable H volume) (hw : WeakHarmonicOnDisk H R) :
    HarmonicOnNhd (H ⋆[lsmul ℝ ℝ, volume] (mollifierBump ε hε).normed volume) (ball 0 (R - ε)) := by
  let b := mollifierBump ε hε
  let η := b.normed volume
  have hs : ContDiff ℝ ∞ η := b.contDiff_normed
  have hc : HasCompactSupport η := b.hasCompactSupport_normed
  intro z hz
  refine ⟨(hc.contDiff_convolution_right _ hH (hs.of_le (by simp))).contDiffAt,
    Filter.mem_of_superset (isOpen_ball.mem_nhds hz) ?_⟩
  intro x hx
  change Δ (H ⋆[lsmul ℝ ℝ, volume] η) x = 0
  let φ : ℂ → ℝ := fun y ↦ η (x - y)
  have hsub : tsupport φ ⊆ closedBall x ε := by
    apply closure_minimal _ isClosed_closedBall
    intro y hy
    have h : x - y ∈ support η := hy
    rw [b.support_normed_eq, mem_ball_zero_iff] at h
    rw [mem_closedBall, dist_comm, dist_eq_norm]
    exact h.le
  have hφ : ContDiff ℝ ∞ φ := by dsimp [φ]; fun_prop
  have hφc : HasCompactSupport φ :=
    IsCompact.of_isClosed_subset (isCompact_closedBall x ε) (isClosed_tsupport _) hsub
  rw [laplacian_convolution hH hs hc]
  convert hw φ hφ hφc (hsub.trans ?_) using 2
  · ext y
    rw [laplacian_const_sub η hs]
  · intro y hy
    rw [mem_closedBall] at hy
    rw [mem_ball] at hx ⊢
    exact (dist_triangle y x 0).trans_lt (by linarith)

private lemma mollifier_tendstoUniformlyOn {G : ℂ → ℝ} (hG : Continuous G)
    {s r : ℝ} (hrs : r < s) {ε : ℕ → ℝ} (hp : ∀ n, 0 < ε n)
    (hε : Tendsto ε atTop (𝓝 0)) :
    TendstoUniformlyOn (fun n ↦ (mollifierBump (ε n) (hp n)).normed volume ⋆[lsmul ℝ ℝ, volume] G)
      G atTop (closedBall 0 r) := by
  rw [Metric.tendstoUniformlyOn_iff]
  intro d hd
  have hu := (isCompact_closedBall (0 : ℂ) s).uniformContinuousOn_of_continuous hG.continuousOn
  obtain ⟨δ, hδ, hclose⟩ := Metric.uniformContinuousOn_iff.mp hu (d / 2) (half_pos hd)
  have he := (Metric.tendsto_nhds.mp hε) (min δ (s - r)) (lt_min hδ (sub_pos.mpr hrs))
  filter_upwards [he] with n hn x hx
  rw [Real.dist_eq, sub_zero, abs_of_pos (hp n)] at hn
  rw [dist_comm]
  refine lt_of_le_of_lt (ContDiffBump.dist_normed_convolution_le
    (φ := mollifierBump (ε n) (hp n)) hG.aestronglyMeasurable ?_) (half_lt_self hd)
  intro y hy
  have hdy : dist y x < ε n := hy
  have hx' : x ∈ closedBall (0 : ℂ) s := closedBall_subset_closedBall hrs.le hx
  have hy' : y ∈ closedBall (0 : ℂ) s := by
    rw [mem_closedBall] at hx ⊢
    have hn' := hn.trans_le (min_le_right δ (s - r))
    linarith [dist_triangle y x 0]
  exact (hclose y hy' x hx' (hdy.trans (hn.trans_le (min_le_left δ (s - r))))).le

private lemma weighted_circleAverage_tendsto {U : ℕ → ℂ → ℝ} {G : ℂ → ℝ} {r : ℝ}
    {K : ℂ → ℝ} (hr : 0 ≤ r) (hU : ∀ n, Continuous (U n))
    (hK : ContinuousOn K (sphere 0 r))
    (hconv : TendstoUniformlyOn U G atTop (closedBall 0 r)) :
    Tendsto (fun n ↦ Real.circleAverage (K • U n) 0 r) atTop
      (𝓝 (Real.circleAverage (K • G) 0 r)) := by
  obtain ⟨C, hC⟩ := (isCompact_sphere (0 : ℂ) r).exists_bound_of_continuousOn hK
  have hmaps : MapsTo (circleMap 0 r) univ (sphere 0 r) :=
    fun θ _ ↦ circleMap_mem_sphere 0 hr θ
  have hK' : Continuous (fun θ ↦ K (circleMap 0 r θ)) :=
    continuousOn_univ.mp (hK.comp (continuous_circleMap 0 r).continuousOn hmaps)
  have hu : TendstoUniformlyOn (fun n θ ↦ K (circleMap 0 r θ) * U n (circleMap 0 r θ))
      (fun θ ↦ K (circleMap 0 r θ) * G (circleMap 0 r θ)) atTop
      (uIcc 0 (2 * Real.pi)) := by
    rw [Metric.tendstoUniformlyOn_iff] at hconv ⊢
    intro d hd
    have hCp : 0 < max C 1 := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
    filter_upwards [hconv (d / max C 1) (div_pos hd hCp)] with n hn θ _
    have hz := circleMap_mem_sphere (0 : ℂ) hr θ
    rw [Real.dist_eq, ← mul_sub, abs_mul, ← Real.dist_eq]
    refine (mul_le_mul_of_nonneg_right ((hC _ hz).trans (le_max_left _ 1)) dist_nonneg).trans_lt ?_
    rw [mul_comm]
    exact (lt_div_iff₀ hCp).mp (hn _ (sphere_subset_closedBall hz))
  have hi := hu.tendsto_intervalIntegral_of_continuousOn (μ := volume)
    (Eventually.of_forall fun n ↦ (hK'.mul ((hU n).comp (continuous_circleMap 0 r))).continuousOn)
  simpa only [Real.circleAverage_def, Pi.smul_apply, Pi.mul_apply, Function.comp_apply, smul_eq_mul] using
    tendsto_const_nhds.mul hi

private lemma harmonic_on_smaller_disk {H : ℂ → ℝ} {R r : ℝ}
    (hr : 0 < r) (hrR : r < R) (hH : ContinuousOn H (ball 0 R))
    (hw : WeakHarmonicOnDisk H R) : HarmonicOnNhd H (ball 0 r) := by
  let s := (r + R) / 2
  have hrs : r < s := by dsimp [s]; linarith
  have hsR : s < R := by dsimp [s]; linarith
  let f : C(closedBall (0 : ℂ) s, ℝ) :=
    ⟨fun z ↦ H z, continuousOn_iff_continuous_domRestrict.mp (hH.mono (closedBall_subset_ball hsR))⟩
  obtain ⟨G, hG⟩ := f.exists_restrict_eq isClosed_closedBall
  have hG' : EqOn G H (closedBall (0 : ℂ) s) := by
    intro z hz
    exact DFunLike.congr_fun hG ⟨z,hz⟩
  have hgWeak : WeakHarmonicOnDisk G s := by
    intro φ hφ hc hφs
    rw [← hw φ hφ hc (hφs.trans (ball_subset_ball hsR.le))]
    apply integral_congr_ae
    filter_upwards with z
    by_cases hz : z ∈ tsupport φ
    · rw [hG' (ball_subset_closedBall (hφs hz))]
    · have hzero : φ =ᶠ[𝓝 z] (fun _ ↦ (0 : ℝ)) :=
        (isClosed_tsupport _).isOpen_compl.eventually_mem hz |>.mono
          fun y hy ↦ notMem_support.mp (fun hh ↦ hy (subset_tsupport _ hh))
      simp [(laplacian_congr_nhds hzero).eq_of_nhds]
  let ε : ℕ → ℝ := fun n ↦ ((s - r) / 2) * (1 / ((n : ℝ) + 1))
  have hp (n : ℕ) : 0 < ε n := mul_pos (half_pos (sub_pos.mpr hrs)) (by positivity)
  have hε : Tendsto ε atTop (𝓝 0) := by
    simpa only [mul_zero] using tendsto_const_nhds.mul
      (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
  let b (n : ℕ) := mollifierBump (ε n) (hp n)
  let U (n : ℕ) := (b n).normed volume ⋆[lsmul ℝ ℝ, volume] (G : ℂ → ℝ)
  have hflip (n : ℕ) : U n = (G : ℂ → ℝ) ⋆[lsmul ℝ ℝ, volume] (b n).normed volume := by
    apply convolution_symm
    apply ContinuousLinearMap.ext
    intro x
    apply ContinuousLinearMap.ext
    intro y
    exact mul_comm _ _
  have hu : TendstoUniformlyOn U (G : ℂ → ℝ) atTop (closedBall 0 r) :=
    mollifier_tendstoUniformlyOn G.continuous hrs hp hε
  have hc (n : ℕ) : Continuous (U n) :=
    ((b n).hasCompactSupport_normed.contDiff_convolution_left (n := 0) (lsmul ℝ ℝ)
      (b n).contDiff_normed G.continuous.locallyIntegrable).continuous
  have hh (n : ℕ) : HarmonicOnNhd (U n) (closedBall 0 r) := by
    rw [hflip]
    have hd : ε n < s - r := by
      have hv : 1 / ((n : ℝ) + 1) ≤ 1 := (div_le_one (by positivity)).2 (by linarith [Nat.cast_nonneg (α := ℝ) n])
      exact (mul_le_of_le_one_right (half_pos (sub_pos.mpr hrs)).le hv).trans_lt
        (half_lt_self (sub_pos.mpr hrs))
    exact fun z hz ↦ mollifier_harmonic (hp n) G.continuous.locallyIntegrable hgWeak z
      (closedBall_subset_ball (by linarith) hz)
  have hci : CircleIntegrable (fun ζ ↦ (G ζ : ℂ)) 0 r :=
    (Complex.continuous_ofReal.comp G.continuous).continuousOn.circleIntegrable hr.le
  let F (w : ℂ) := Real.circleAverage (fun ζ ↦ herglotzRieszKernel 0 w ζ • (G ζ : ℂ)) 0 r
  have hf : AnalyticOnNhd ℂ F (sphere (0 : ℂ) |r|)ᶜ :=
    analyticOnNhd_circleAverage_herglotzRieszKernel_smul hci
  have hoff (w : ℂ) (hw' : w ∈ ball 0 r) : w ∉ sphere (0 : ℂ) |r| := by
    rw [mem_sphere, abs_of_pos hr]
    exact (mem_ball.mp hw').ne
  have heq : EqOn (fun w ↦ (F w).re) H (ball 0 r) := by
    intro w hw'
    let K := Complex.re ∘ herglotzRieszKernel 0 w
    have hkc : ContinuousOn K (sphere 0 r) :=
      Complex.continuous_re.comp_continuousOn
        (by simpa only [abs_of_pos hr] using continuousOn_herglotzRieszKernel_sphere (hoff w hw'))
    have hlimit := weighted_circleAverage_tendsto hr.le hc hkc hu
    have hmean (n : ℕ) : Real.circleAverage (K • U n) 0 r = U n w := by
      rw [← (hh n).circleAverage_poissonKernel_smul hw']
      apply Real.circleAverage_congr_sphere
      intro z _
      rw [poissonKernel_eq_re_herglotzRieszKernel]
    simp_rw [hmean] at hlimit
    change (F w).re = H w
    rw [show (F w).re = Real.circleAverage (K • (G : ℂ → ℝ)) 0 r from
      re_circleAverage_herglotzRieszKernel_smul (G.continuous.continuousOn.circleIntegrable hr.le) (hoff w hw')]
    exact (tendsto_nhds_unique hlimit (hu.tendsto_at (ball_subset_closedBall hw'))).trans
      (hG' (ball_subset_closedBall (ball_subset_ball hrs.le hw')))
  intro z hz
  exact (harmonicAt_congr_nhds (eventuallyEq_of_mem (isOpen_ball.mem_nhds hz) heq)).mp
    (hf z (hoff z hz)).harmonicAt_re

/-- Weyl regularity on an open disk, with a holomorphic representative of its continuous
weak solution. The approximations use normalized radial smooth bumps. -/
theorem weyl_lemma_harmonicOnNhd_of_weak_harmonic {H : ℂ → ℝ} {R : ℝ}
    (hH : ContinuousOn H (ball 0 R)) (hw : WeakHarmonicOnDisk H R) :
    HarmonicOnNhd H (ball 0 R) ∧
      ∃ F : ℂ → ℂ, AnalyticOnNhd ℂ F (ball 0 R) ∧ EqOn (fun z ↦ (F z).re) H (ball 0 R) := by
  have hh : HarmonicOnNhd H (ball 0 R) := by
    intro z hz
    have hzr : ‖z‖ < R := mem_ball_zero_iff.mp hz
    let r := (‖z‖ + R) / 2
    exact harmonic_on_smaller_disk (r := r) (by dsimp [r]; linarith [norm_nonneg z])
      (by dsimp [r]; linarith) hH hw z (mem_ball_zero_iff.mpr (by dsimp [r]; linarith))
  exact ⟨hh, hh.exists_analyticOnNhd_ball_re_eq⟩

/-- The affine and quadratic correction of the northeast minimizer, folded across both walls. -/
noncomputable def neFoldedH (v : ℝ × ℝ → ℝ) (a : ℝ) (z : ℂ) : ℝ :=
  neHarmonicH v a (z.re, z.im)

private def negativeQuarter : Set ℂ := {z | z.re < 0 ∧ z.im < 0}

private lemma negativeQuarter_measurable : MeasurableSet negativeQuarter :=
  (isOpen_lt continuous_re continuous_const).measurableSet.inter
    (isOpen_lt continuous_im continuous_const).measurableSet

set_option maxHeartbeats 1000000 in
private lemma ae_off_axes : ∀ᵐ z : ℂ ∂volume, z.re ≠ 0 ∧ z.im ≠ 0 := by
  have h : ∀ᵐ x : ℝ ∂volume, x ≠ 0 := by
    exact (measure_eq_zero_iff_ae_notMem.mp (measure_singleton (0 : ℝ)))
  have hp : ∀ᵐ p : ℝ × ℝ ∂(volume.prod volume), p.1 ≠ 0 ∧ p.2 ≠ 0 :=
    (Measure.quasiMeasurePreserving_fst.ae h).and (Measure.quasiMeasurePreserving_snd.ae h)
  have he := Complex.volume_preserving_equiv_real_prod.quasiMeasurePreserving.ae hp
  simpa only [Complex.measurableEquivRealProd_apply] using he

private lemma four_quadrant_integral {f : ℂ → ℝ} (hf : Integrable f volume) :
    (∫ z, f z) = ∫ z in negativeQuarter, f z + f (-z) + f (conj z) + f (-conj z) := by
  let neg : ℂ ≃ₗᵢ[ℝ] ℂ := LinearIsometryEquiv.neg ℝ
  let negConj := conjLIE.trans neg
  let q₀ := negativeQuarter
  let q₁ := neg ⁻¹' q₀
  let q₂ := conjLIE ⁻¹' q₀
  let q₃ := negConj ⁻¹' q₀
  have hm₁ : MeasurableSet q₁ := neg.continuous.measurable negativeQuarter_measurable
  have hm₂ : MeasurableSet q₂ := conjLIE.continuous.measurable negativeQuarter_measurable
  have hm₃ : MeasurableSet q₃ := negConj.continuous.measurable negativeQuarter_measurable
  have h₁ : ∫ z in q₁, f z = ∫ z in q₀, f (-z) := by
    simpa [q₁, neg] using neg.measurePreserving.setIntegral_preimage_emb
      neg.toMeasurableEquiv.measurableEmbedding (fun z ↦ f (-z)) q₀
  have h₂ : ∫ z in q₂, f z = ∫ z in q₀, f (conj z) := by
    simpa [q₂] using conjLIE.measurePreserving.setIntegral_preimage_emb
      conjLIE.toMeasurableEquiv.measurableEmbedding (fun z ↦ f (conj z)) q₀
  have h₃ : ∫ z in q₃, f z = ∫ z in q₀, f (-conj z) := by
    simpa [q₃, negConj, neg] using negConj.measurePreserving.setIntegral_preimage_emb
      negConj.toMeasurableEquiv.measurableEmbedding (fun z ↦ f (-conj z)) q₀
  have disj₁ : Disjoint q₀ q₁ := by
    refine Set.disjoint_left.mpr fun z h₀ h₁' ↦ ?_
    have ha : z.re < 0 := h₀.1
    have hb : (-z).re < 0 := h₁'.1
    rw [neg_re] at hb
    linarith
  have disj₂ : Disjoint (q₀ ∪ q₁) q₂ := by
    refine Set.disjoint_left.mpr fun z hz ht ↦ ?_
    have h₂' : z.re < 0 ∧ 0 < z.im := by
      simpa [q₂, q₀, negativeQuarter] using ht
    rcases hz with hz | hz
    · exact (not_lt_of_ge h₂'.2.le) hz.2
    · have hb : (-z).re < 0 := hz.1
      rw [neg_re] at hb
      linarith [h₂'.1]
  have disj₃ : Disjoint ((q₀ ∪ q₁) ∪ q₂) q₃ := by
    refine Set.disjoint_left.mpr fun z hz ht ↦ ?_
    have h₃' : 0 < z.re ∧ z.im < 0 := by
      simpa [q₃, negConj, neg, q₀, negativeQuarter] using ht
    rcases hz with (hz | hz) | hz
    · exact (not_lt_of_ge h₃'.1.le) hz.1
    · have hb : (-z).im < 0 := hz.2
      rw [neg_im] at hb
      linarith [h₃'.2]
    · exact (not_lt_of_ge h₃'.1.le) hz.1
  have hcover : (univ : Set ℂ) =ᵐ[volume] ((q₀ ∪ q₁) ∪ q₂) ∪ q₃ := by
    filter_upwards [ae_off_axes] with z hz
    simp [q₀, q₁, q₂, q₃, negConj, neg, negativeQuarter]
    rcases lt_or_gt_of_ne hz.1 with hr | hr <;>
      rcases lt_or_gt_of_ne hz.2 with hi | hi <;> simp [hr, hi]
  rw [← setIntegral_univ, setIntegral_congr_set hcover,
    setIntegral_union disj₃ hm₃ hf.integrableOn hf.integrableOn,
    setIntegral_union disj₂ hm₂ hf.integrableOn hf.integrableOn,
    setIntegral_union disj₁ hm₁ hf.integrableOn hf.integrableOn, h₁, h₂, h₃]
  have hi₀ : IntegrableOn f q₀ := hf.integrableOn
  have hi₁ : IntegrableOn (fun z ↦ f (-z)) q₀ :=
    (neg.measurePreserving.integrable_comp_of_integrable hf).integrableOn
  have hi₂ : IntegrableOn (fun z ↦ f (conj z)) q₀ :=
    (conjLIE.measurePreserving.integrable_comp_of_integrable hf).integrableOn
  have hi₃ : IntegrableOn (fun z ↦ f (-conj z)) q₀ :=
    (negConj.measurePreserving.integrable_comp_of_integrable hf).integrableOn
  symm
  refine (integral_add ((hi₀.add hi₁).add hi₂) hi₃).trans ?_
  simp only [Pi.add_apply]
  have hi₀₁ : IntegrableOn (fun z ↦ f z + f (-z)) q₀ := hi₀.add hi₁
  rw [integral_add hi₀₁ hi₂, integral_add hi₀ hi₁]

private lemma folded_coordinates_mem_square {R : ℝ} (hR : R ≤ 1)
    {z : ℂ} (hz : z ∈ ball 0 R) :
    (1 - |z.re|, 1 - |z.im|) ∈ unitClosedSquare := by
  have hn := (mem_ball_zero_iff.mp hz).le.trans hR
  have hr := (Complex.abs_re_le_norm z).trans hn
  have hi := (Complex.abs_im_le_norm z).trans hn
  change (1 - |z.re| ∈ Icc (0 : ℝ) 1) ∧ (1 - |z.im| ∈ Icc (0 : ℝ) 1)
  exact ⟨⟨sub_nonneg.mpr hr, sub_le_self _ (abs_nonneg _)⟩,
    ⟨sub_nonneg.mpr hi, sub_le_self _ (abs_nonneg _)⟩⟩

theorem neFoldedH_continuousOn {a R : ℝ} (Mmin : Ch45MinimizerAt a) (hR : R ≤ 1) :
    ContinuousOn (neFoldedH Mmin.v a) (ball 0 R) := by
  have hv : ContinuousOn (fun z : ℂ ↦ Mmin.v (1 - |z.re|, 1 - |z.im|)) (ball 0 R) :=
    Mmin.hCont.comp (by fun_prop) (fun _ hz ↦ folded_coordinates_mem_square hR hz)
  unfold neFoldedH neHarmonicH neReflectedF
  exact (hv.add (by fun_prop)).sub (by fun_prop)

private lemma neFoldedH_neg (v : ℝ × ℝ → ℝ) (a : ℝ) (z : ℂ) :
    neFoldedH v a (-z) = neFoldedH v a z := by
  simp [neFoldedH, neHarmonicH, neReflectedF]

private lemma neFoldedH_conj (v : ℝ × ℝ → ℝ) (a : ℝ) (z : ℂ) :
    neFoldedH v a (conj z) = neFoldedH v a z := by
  simp [neFoldedH, neHarmonicH, neReflectedF]

/-- The quarter-disk Green identity for the correction of the minimizer by the affine wall
slope and the quadratic of Laplacian three. The tests are symmetrized across both walls,
so their normal derivatives vanish there. The identity encodes the interior equation
and the homogeneous normal trace of the corrected function on the straight walls. -/
def NeQuarterWeakNeumann (v : ℝ × ℝ → ℝ) (a R : ℝ) : Prop :=
  ∀ φ : ℂ → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ → tsupport φ ⊆ ball 0 R →
    ∫ z in negativeQuarter ∩ ball 0 R, neFoldedH v a z *
      (Δ φ z + Δ φ (-z) + Δ φ (conj z) + Δ φ (-conj z)) = 0

theorem neFoldedH_weakHarmonicOnDisk {a R : ℝ} (Mmin : Ch45MinimizerAt a)
    (hR : R ≤ 1) (hN : NeQuarterWeakNeumann Mmin.v a R) :
    WeakHarmonicOnDisk (neFoldedH Mmin.v a) R := by
  intro φ hs hc hsub
  have hΔc : Continuous (Δ φ) := by
    rw [laplacian_eq_iteratedFDeriv_complexPlane]
    have hd : Continuous (iteratedFDeriv ℝ 2 φ) := hs.continuous_iteratedFDeriv (by simp)
    fun_prop
  have hΔsupp : support (Δ φ) ⊆ tsupport φ := by
    intro z hz
    by_contra hn
    have hzero : φ =ᶠ[𝓝 z] (fun _ ↦ (0 : ℝ)) :=
      (isClosed_tsupport _).isOpen_compl.eventually_mem hn |>.mono
        fun y hy ↦ notMem_support.mp (fun hh ↦ hy (subset_tsupport _ hh))
    exact hz (by simpa using (laplacian_congr_nhds hzero).eq_of_nhds)
  have hprod : Integrable (fun z ↦ neFoldedH Mmin.v a z * Δ φ z) volume := by
    have hp : support (fun z ↦ neFoldedH Mmin.v a z * Δ φ z) ⊆ tsupport φ :=
      fun z hz ↦ hΔsupp (fun he ↦ hz (mul_eq_zero_of_right _ he))
    exact (integrableOn_iff_integrable_of_support_subset hp).mp
      (((neFoldedH_continuousOn Mmin hR).mono hsub).mul hΔc.continuousOn |>.integrableOn_compact hc)
  rw [four_quadrant_integral hprod, ← hN φ hs hc hsub]
  simp only [neFoldedH_neg, neFoldedH_conj, ← mul_add]
  apply setIntegral_eq_of_subset_of_forall_sdiff_eq_zero negativeQuarter_measurable inter_subset_left
  intro z hz
  have hz' : z ∉ ball (0 : ℂ) R := fun hb ↦ hz.2 ⟨hz.1, hb⟩
  have hzero (w : ℂ) (hw : ‖w‖ = ‖z‖) : Δ φ w = 0 := by
    apply notMem_support.mp
    intro hmem
    apply hz'
    exact mem_ball_zero_iff.mpr (hw ▸ mem_ball_zero_iff.mp (hsub (hΔsupp hmem)))
  simp [hzero z rfl, hzero (-z) (norm_neg _), hzero (conj z) (norm_conj _),
    hzero (-conj z) (by simp)]

/-- Published interior regularity and the quarter-disk weak Neumann equation for the minimizer. -/
structure Ch45PublishedMRZInputsWithoutWeyl {a : ℝ} (Mmin : Ch45MinimizerAt a) where
  hInteriorDiff : ∀ y ∈ unitOpenSquare, DifferentiableAt ℝ Mmin.v y
  hMRZ_subsingleton : ∀ (c₀ : ℝ) (p : ℝ × ℝ), p ∈ openProductSquare a →
    IsSupportingAffine Mmin.v c₀ p →
    (affineContactSet Mmin.v c₀ p ∩ unitBoundary = ∅) →
    (affineContactSet Mmin.v c₀ p).Subsingleton
  hHighProdOpen : IsOpen (highProductRegion Mmin.v a)
  hGradContOnOpen : ContinuousOn (grad2D Mmin.v) unitOpenSquare
  hGradLipOnSegment : ∀ z y : ℝ × ℝ,
    (∀ s ∈ Icc (0 : ℝ) 1, (1 - s) • z + s • y ∈ highProductRegion Mmin.v a) →
    ((grad2D Mmin.v z).1 - (grad2D Mmin.v y).1) ^ 2 +
      ((grad2D Mmin.v z).2 - (grad2D Mmin.v y).2) ^ 2 ≤
      9 * ((z.1 - y.1) ^ 2 + (z.2 - y.2) ^ 2)
  hQuarterNeumann : ∀ {R : ℝ}, 0 < R → R < 1 / 2 →
    neQuarterDisk R ⊆ highProductRegion Mmin.v a → NeQuarterWeakNeumann Mmin.v a R

private lemma quarter_turn_mem_ball {R : ℝ} {z : ℂ} (hz : z ∈ ball 0 R) : I * z ∈ ball 0 R := by
  simpa [mem_ball_zero_iff, norm_mul] using hz

private lemma neFoldedH_turn {a R : ℝ} (Mmin : Ch45MinimizerAt a) (hR : R ≤ 1)
    {z : ℂ} (hz : z ∈ ball 0 R) : neFoldedH Mmin.v a (I * z) = neFoldedH Mmin.v a z := by
  have hs := Mmin.hSymm _ (folded_coordinates_mem_square hR hz)
  simp only [neFoldedH, neHarmonicH, neReflectedF, mul_re, mul_im, I_re, I_im, zero_mul,
    one_mul, zero_sub, zero_add, abs_neg, neg_sq]
  rw [hs, add_comm |z.im| |z.re|, add_comm (z.im ^ 2) (z.re ^ 2)]

theorem Ch45PublishedMRZInputsWithoutWeyl.exists_holomorphic_fold
    {a : ℝ} {Mmin : Ch45MinimizerAt a} (hPub : Ch45PublishedMRZInputsWithoutWeyl Mmin)
    {R : ℝ} (hR : 0 < R) (hRh : R < 1 / 2)
    (hq : neQuarterDisk R ⊆ highProductRegion Mmin.v a) :
    ∃ h : ℂ → ℂ, AnalyticOnNhd ℂ h (ball 0 R) ∧
      EqOn (fun z ↦ (h z).re) (neFoldedH Mmin.v a) (ball 0 R) ∧
      ∀ z, h (I * z) = h z := by
  have hR₁ : R ≤ 1 := by linarith
  obtain ⟨F, hF, hEq⟩ := (weyl_lemma_harmonicOnNhd_of_weak_harmonic
    (neFoldedH_continuousOn Mmin hR₁)
    (neFoldedH_weakHarmonicOnDisk Mmin hR₁ (hPub.hQuarterNeumann hR hRh hq))).2
  let T (z : ℂ) := I * z
  have hTT (z : ℂ) : T (T z) = -z := by simp [T, ← mul_assoc]
  have hTTTT (z : ℂ) : T (T (T (T z))) = z := by rw [hTT, hTT, neg_neg]
  let h (z : ℂ) := (F z + F (T z) + F (T (T z)) + F (T (T (T z)))) * (1 / 4 : ℝ)
  have hT : AnalyticOnNhd ℂ T (ball 0 R) := by
    intro z _
    exact analyticAt_const.mul analyticAt_id
  have hmap : MapsTo T (ball 0 R) (ball 0 R) := fun _ hz ↦ quarter_turn_mem_ball hz
  have hFT := hF.comp hT hmap
  have hFTT := hFT.comp hT hmap
  have hFTTT := hFTT.comp hT hmap
  refine ⟨h, ?_, ?_, ?_⟩
  · exact (((hF.add hFT).add hFTT).add hFTTT).mul analyticOnNhd_const
  · intro z hz
    dsimp only [h]
    simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero,
      Complex.add_re, hEq hz, hEq (hmap hz), hEq (hmap (hmap hz)), hEq (hmap (hmap (hmap hz)))]
    rw [show neFoldedH Mmin.v a (T (T (T z))) = neFoldedH Mmin.v a (T (T z)) from
      neFoldedH_turn Mmin hR₁ (hmap (hmap hz)),
      show neFoldedH Mmin.v a (T (T z)) = neFoldedH Mmin.v a (T z) from
        neFoldedH_turn Mmin hR₁ (hmap hz),
      show neFoldedH Mmin.v a (T z) = neFoldedH Mmin.v a z from neFoldedH_turn Mmin hR₁ hz]
    ring
  · intro z
    change h (T z) = h z
    dsimp only [h]
    rw [hTTTT]
    ring

private lemma folded_poisson_convex {a R : ℝ} (Mmin : Ch45MinimizerAt a) (hR : R ≤ 1) :
    ConvexOn ℝ (ball (0 : ℂ) R) (fun z ↦ neReflectedF Mmin.v a (z.re,z.im)) := by
  let p (z : ℂ) := ((1 - |z.re|), (1 - |z.im|))
  refine ⟨convex_ball _ _, ?_⟩
  intro z hz w hw α β hα hβ hab
  let m := α • z + β • w
  have hm := (convex_ball (0 : ℂ) R) hz hw hα hβ hab
  have hzp : p z ∈ unitClosedSquare := folded_coordinates_mem_square hR hz
  have hwp : p w ∈ unitClosedSquare := folded_coordinates_mem_square hR hw
  have hmp : p m ∈ unitClosedSquare := folded_coordinates_mem_square hR hm
  have habs (x y : ℝ) : |α * x + β * y| ≤ α * |x| + β * |y| := by
    simpa only [abs_mul, abs_of_nonneg hα, abs_of_nonneg hβ] using abs_add_le (α*x) (β*y)
  have hp₁ : (α • p z + β • p w).1 ≤ (p m).1 := by
    dsimp [p, m]
    simp only [Complex.mul_re, ofReal_re, ofReal_im, zero_mul, sub_zero]
    linarith only [habs z.re w.re, hab]
  have hp₂ : (α • p z + β • p w).2 ≤ (p m).2 := by
    dsimp [p, m]
    simp only [Complex.mul_im, ofReal_re, ofReal_im, zero_mul, add_zero]
    linarith only [habs z.im w.im, hab]
  have hmix := Mmin.hConv.1 hzp hwp hα hβ hab
  have hsl := Mmin.hUpperSlope _ _ hmix hmp hp₁ hp₂
  have hcv := Mmin.hConv.2 hzp hwp hα hβ hab
  change neReflectedF Mmin.v a (m.re,m.im) ≤
    α * neReflectedF Mmin.v a (z.re,z.im) + β * neReflectedF Mmin.v a (w.re,w.im)
  unfold neReflectedF
  change Mmin.v (p m) + (a + 1) * (|m.re| + |m.im|) ≤
    α * (Mmin.v (p z) + (a + 1) * (|z.re| + |z.im|)) +
    β * (Mmin.v (p w) + (a + 1) * (|w.re| + |w.im|))
  dsimp [p] at hsl hcv ⊢
  linarith only [hsl, hcv, congrArg (fun t : ℝ ↦ (a + 1) * t) hab]

private lemma real_line_partial {f : ℂ → ℂ} {z e : ℂ} {t : ℝ}
    (hf : DifferentiableAt ℂ f (z + t • e)) :
    HasDerivAt (fun u : ℝ ↦ (f (z + u • e)).re) (deriv f (z + t • e) * e).re t := by
  have hline : HasDerivAt (fun u : ℂ ↦ z + u * e) e (t : ℂ) := by
    simpa using ((hasDerivAt_id (t : ℂ)).mul_const e).const_add z
  simpa only [Complex.real_smul, Function.comp_apply, id_eq] using
    (hf.hasDerivAt.comp (t : ℂ) hline).real_of_complex

private lemma quarter_turn_deriv_zero {f : ℂ → ℂ} (hf : DifferentiableAt ℂ f 0)
    (hturn : ∀ z, f (I * z) = f z) : deriv f 0 = 0 := by
  have hI : HasDerivAt (fun z : ℂ ↦ I * z) I 0 := by
    simpa using (hasDerivAt_id (0 : ℂ)).const_mul I
  have hc := (show HasDerivAt f (deriv f 0) (I * 0) by simpa using hf.hasDerivAt).comp 0 hI
  change HasDerivAt (fun z : ℂ ↦ f (I * z)) (deriv f 0 * I) 0 at hc
  simp only [hturn] at hc
  have heq := hc.deriv
  have hne : I - 1 ≠ 0 := by
    intro he
    have him := congrArg Complex.im (sub_eq_zero.mp he)
    simp at him
  exact (mul_eq_zero.mp (show deriv f 0 * (I - 1) = 0 by rw [mul_sub, mul_one, ← heq, sub_self])).resolve_right hne

private lemma folded_poisson_hessian_nonneg {a R : ℝ} (Mmin : Ch45MinimizerAt a)
    (hR : R ≤ 1) {f : ℂ → ℂ} (hf : DifferentiableOn ℂ f (ball 0 R))
    (heq : EqOn (fun z ↦ (f z).re) (neFoldedH Mmin.v a) (ball 0 R))
    {z : ℂ} (hz : z ∈ ball 0 R) (e : ℂ) :
    0 ≤ (deriv (deriv f) z * e ^ 2).re + 3 / 2 * ‖e‖ ^ 2 := by
  let path (t : ℝ) := z + t • e
  let U := path ⁻¹' ball 0 R
  have hU : IsOpen U := isOpen_ball.preimage (by dsimp [path]; fun_prop)
  have hU₀ : (0 : ℝ) ∈ U := by simpa [U, path] using hz
  let G (t : ℝ) := (f (path t)).re +
    (3 / 4 : ℝ) * ((z.re + t * e.re) ^ 2 + (z.im + t * e.im) ^ 2)
  let G' (t : ℝ) := (deriv f (path t) * e).re +
    (3 / 2 : ℝ) * ((z.re + t * e.re) * e.re + (z.im + t * e.im) * e.im)
  have hpath : (AffineMap.lineMap z (z + e) : ℝ → ℂ) = path := by
    ext t
    simp [AffineMap.lineMap_apply_module', path, add_comm]
  have hc := (folded_poisson_convex Mmin hR).comp_affineMap (AffineMap.lineMap z (z + e))
  have hc' : ConvexOn ℝ U G := by
    rw [show (AffineMap.lineMap z (z + e) ⁻¹' ball 0 R) = U by rw [hpath]] at hc
    apply hc.congr
    intro t ht
    simp only [Function.comp_apply, hpath, G]
    rw [show (f (path t)).re = neFoldedH Mmin.v a (path t) from heq ht]
    simp only [neFoldedH, neHarmonicH, path, add_re, add_im, smul_re, smul_im, smul_eq_mul]
    ring
  have hd (t : ℝ) (ht : t ∈ U) : HasDerivAt G (G' t) t := by
    have hr := ((hasDerivAt_id t).mul_const e.re).const_add z.re
    have hi := ((hasDerivAt_id t).mul_const e.im).const_add z.im
    have hq := (((hr.pow 2).add (hi.pow 2)).const_mul (3 / 4 : ℝ))
    have hval := real_line_partial (e := e) (hf.differentiableAt (isOpen_ball.mem_nhds ht))
    convert hval.add hq using 1
    · rfl
    · dsimp [G', path]
      ring
  have hd₂ : HasDerivAt G'
      ((deriv (deriv f) z * e ^ 2).re + (3 / 2 : ℝ) * ‖e‖ ^ 2) 0 := by
    have hr := ((hasDerivAt_id (0 : ℝ)).mul_const e.re).const_add z.re
    have hi := ((hasDerivAt_id (0 : ℝ)).mul_const e.im).const_add z.im
    have hq := (((hr.mul_const e.re).add (hi.mul_const e.im)).const_mul (3 / 2 : ℝ))
    have hz₀ : path 0 = z := by simp [path]
    have hdf : DifferentiableAt ℂ (fun w ↦ deriv f w * e) (path 0) := by
      rw [hz₀]
      exact ((hf.deriv isOpen_ball).differentiableAt (isOpen_ball.mem_nhds hz)).mul_const e
    have hv := real_line_partial (z := z) (e := e) (t := 0) hdf
    convert hv.add hq using 1
    · rfl
    · have hder := (((hf.deriv isOpen_ball).differentiableAt
          (isOpen_ball.mem_nhds hz)).hasDerivAt.mul_const e).deriv
      rw [Complex.sq_norm, Complex.normSq_apply]
      simp only [zero_smul, add_zero, hder, pow_two, mul_assoc, one_mul]
  have hmon := hc'.monotoneOn_deriv (fun t ht ↦ (hd t ht).differentiableAt)
  have hD : HasDerivAt (deriv G)
      ((deriv (deriv f) z * e ^ 2).re + (3 / 2 : ℝ) * ‖e‖ ^ 2) 0 :=
    hd₂.congr_of_eventuallyEq ((hU.eventually_mem hU₀).mono fun t ht ↦ (hd t ht).deriv)
  have h := hmon.derivWithin_nonneg (x := (0 : ℝ))
  rwa [hD.hasDerivWithinAt.derivWithin (hU.uniqueDiffWithinAt hU₀)] at h

private lemma folded_poisson_hessian_bound {a R : ℝ} (Mmin : Ch45MinimizerAt a)
    (hR : R ≤ 1) {f : ℂ → ℂ} (hf : DifferentiableOn ℂ f (ball 0 R))
    (heq : EqOn (fun z ↦ (f z).re) (neFoldedH Mmin.v a) (ball 0 R))
    {z : ℂ} (hz : z ∈ ball 0 R) : ‖deriv (deriv f) z‖ ≤ 3 / 2 := by
  set w := deriv (deriv f) z
  obtain ⟨e, he⟩ := IsAlgClosed.exists_pow_nat_eq (-conj w) (n := 2) (by norm_num)
  have hn : ‖e‖ ^ 2 = ‖w‖ := by rw [← norm_pow, he, norm_neg, norm_conj]
  have hw : (w * (-conj w)).re = -‖w‖ ^ 2 := by
    rw [Complex.sq_norm, Complex.normSq_apply, mul_neg, neg_re]
    simp [Complex.mul_re]
  have h := folded_poisson_hessian_nonneg Mmin hR hf heq hz e
  rw [← show w = deriv (deriv f) z from rfl, he, hw, hn] at h
  by_contra! ht
  nlinarith only [h, mul_pos (by linarith : 0 < ‖w‖) (sub_pos.mpr ht)]

private noncomputable def centeredComplex (y : ℝ × ℝ) : ℂ := ⟨y.1 - 1, y.2 - 1⟩

private lemma centeredComplex_norm (y : ℝ × ℝ) :
    ‖centeredComplex y‖ = √((y.1 - 1) ^ 2 + (y.2 - 1) ^ 2) := by
  simp [centeredComplex, Complex.norm_def, normSq_apply, pow_two]

private lemma centeredComplex_mem {y : ℝ × ℝ} {R : ℝ} (hR : 0 < R)
    (hy : y ∈ neQuarterDisk R) : centeredComplex y ∈ ball 0 R := by
  rw [mem_ball_zero_iff, centeredComplex_norm]
  exact (Real.sqrt_lt' hR).mpr hy.2

private lemma folded_gradient {a R : ℝ} (Mmin : Ch45MinimizerAt a) (hR : 0 < R)
    (hd : ∀ y ∈ unitOpenSquare, DifferentiableAt ℝ Mmin.v y)
    {f : ℂ → ℂ} (hf : DifferentiableOn ℂ f (ball 0 R))
    (heq : EqOn (fun z ↦ (f z).re) (neFoldedH Mmin.v a) (ball 0 R))
    {y : ℝ × ℝ} (hy : y ∈ neQuarterDisk R) :
    grad2D Mmin.v y =
      (a + 1 + (deriv f (centeredComplex y)).re + 3 / 2 * (y.1 - 1),
       a + 1 - (deriv f (centeredComplex y)).im + 3 / 2 * (y.2 - 1)) := by
  have hval (w : ℝ × ℝ) (hw : w ∈ neQuarterDisk R) :
      Mmin.v w = (f (centeredComplex w)).re +
        (3 / 4 : ℝ) * ((w.1 - 1) ^ 2 + (w.2 - 1) ^ 2) +
        (a + 1) * ((w.1 - 1) + (w.2 - 1)) := by
    have hv := heq (centeredComplex_mem hR hw)
    change (f (centeredComplex w)).re = neFoldedH Mmin.v a (centeredComplex w) at hv
    have h₁ : w.1 - 1 < 0 := sub_neg.mpr hw.1.1.2
    have h₂ : w.2 - 1 < 0 := sub_neg.mpr hw.1.2.2
    have h₁' : 1 - |w.1 - 1| = w.1 := by rw [abs_of_neg h₁]; ring
    have h₂' : 1 - |w.2 - 1| = w.2 := by rw [abs_of_neg h₂]; ring
    rw [hv]
    dsimp [neFoldedH, neHarmonicH, neReflectedF, centeredComplex]
    rw [h₁', h₂', abs_of_neg h₁, abs_of_neg h₂]
    ring
  have hOpen : IsOpen (neQuarterDisk R) := by
    change IsOpen ((Ioo (0 : ℝ) 1 ×ˢ Ioo (0 : ℝ) 1) ∩
      {y : ℝ × ℝ | (y.1 - 1) ^ 2 + (y.2 - 1) ^ 2 < R ^ 2})
    exact (isOpen_Ioo.prod isOpen_Ioo).inter (isOpen_lt (by fun_prop) continuous_const)
  have hdiff := hf.differentiableAt (isOpen_ball.mem_nhds (centeredComplex_mem hR hy))
  have hdirection (d : ℝ × ℝ) :
      fderiv ℝ Mmin.v y d =
        (deriv f (centeredComplex y) * (⟨d.1, d.2⟩ : ℂ)).re +
        (3 / 2 : ℝ) * ((y.1 - 1) * d.1 + (y.2 - 1) * d.2) + (a + 1) * (d.1 + d.2) := by
    let e : ℂ := ⟨d.1, d.2⟩
    let path (t : ℝ) := y + t • d
    have hpath : HasDerivAt path d 0 := by
      simpa [path] using ((hasDerivAt_id (0 : ℝ)).smul_const d).const_add y
    have hv₀ : HasFDerivAt Mmin.v (fderiv ℝ Mmin.v y) (path 0) := by
      simpa [path] using (hd y hy.1).hasFDerivAt
    have hv := hv₀.comp_hasDerivAt 0 hpath
    have hnear : ∀ᶠ t in 𝓝 (0 : ℝ), path t ∈ neQuarterDisk R :=
      hpath.continuousAt.eventually_mem (hOpen.mem_nhds (by simpa [path] using hy))
    have hr := ((hasDerivAt_id (0 : ℝ)).mul_const d.1).const_add (y.1 - 1)
    have hi := ((hasDerivAt_id (0 : ℝ)).mul_const d.2).const_add (y.2 - 1)
    have hq := (((hr.pow 2).add (hi.pow 2)).const_mul (3 / 4 : ℝ))
    have hlin := (hr.add hi).const_mul (a + 1)
    have hfd := real_line_partial (z := centeredComplex y) (e := e) (t := 0)
      (by simpa using hdiff)
    have hevent :
        Mmin.v ∘ path =ᶠ[𝓝 0] (fun t ↦ (f (centeredComplex y + t • e)).re +
          (3 / 4 : ℝ) * ((y.1 - 1 + t * d.1) ^ 2 + (y.2 - 1 + t * d.2) ^ 2) +
          (a + 1) * ((y.1 - 1 + t * d.1) + (y.2 - 1 + t * d.2))) := by
      filter_upwards [hnear] with t ht
      have hc : centeredComplex (path t) = centeredComplex y + t • e := by
        apply Complex.ext <;>
          simp [centeredComplex, path, e, Complex.mul_re, Complex.mul_im] <;> ring
      rw [Function.comp_apply, hval _ ht, hc]
      dsimp [path]
      ring
    have hfinal := ((hfd.add hq).add hlin).congr_of_eventuallyEq hevent
    rw [← hv.deriv, hfinal.deriv]
    simp only [zero_smul, add_zero, id_eq, zero_mul, one_mul]
    ring
  apply Prod.ext
  · dsimp only [grad2D]
    rw [hdirection]
    simp [Complex.mul_re]
    ring
  · dsimp only [grad2D]
    rw [hdirection]
    simp [Complex.mul_re]
    ring

private lemma imaginary_line_partial {f : ℂ → ℂ} {z e : ℂ} {t : ℝ}
    (hf : DifferentiableAt ℂ f (z + t • e)) :
    HasDerivAt (fun u : ℝ ↦ (f (z + u • e)).im) (deriv f (z + t • e) * e).im t := by
  have hg : DifferentiableAt ℂ (fun z ↦ -I * f z) (z + t • e) := hf.const_mul _
  convert real_line_partial (e := e) hg using 1
  · ext u
    simp [Complex.mul_re]
  · rw [deriv_const_mul (c := -I) hf, mul_assoc]
    simp [Complex.mul_re]

private lemma folded_radial_data {a R : ℝ} (Mmin : Ch45MinimizerAt a) (hR : 0 < R)
    (hd : ∀ y ∈ unitOpenSquare, DifferentiableAt ℝ Mmin.v y)
    {f : ℂ → ℂ} (hf : DifferentiableOn ℂ f (ball 0 R))
    (heq : EqOn (fun z ↦ (f z).re) (neFoldedH Mmin.v a) (ball 0 R))
    (hzero : deriv f 0 = 0) (y : ℝ × ℝ) (hy : y ∈ neQuarterDisk R) :
    let r := √((y.1 - 1) ^ 2 + (y.2 - 1) ^ 2)
    ∃ γ₁ γ₂ γ₁' γ₂' : ℝ → ℝ,
      r < R ∧
      γ₁ r = (grad2D Mmin.v y).1 ∧ γ₂ r = (grad2D Mmin.v y).2 ∧
      γ₁ 0 = a + 1 ∧ γ₂ 0 = a + 1 ∧
      γ₁ r - γ₁ 0 = ∫ t in (0 : ℝ)..r, γ₁' t ∧
      γ₂ r - γ₂ 0 = ∫ t in (0 : ℝ)..r, γ₂' t ∧
      IntervalIntegrable γ₁' volume 0 r ∧ IntervalIntegrable γ₂' volume 0 r ∧
      ∀ t ∈ Icc (0 : ℝ) r, ∃ z : ℂ, ‖z‖ = t ∧ z ∈ ball 0 R ∧
        |γ₁' t| ≤ 3 / 2 + ‖deriv (deriv f) z‖ ∧
        |γ₂' t| ≤ 3 / 2 + ‖deriv (deriv f) z‖ := by
  intro r
  let w := centeredComplex y
  have hr : ‖w‖ = r := centeredComplex_norm y
  have hw : w ∈ ball 0 R := centeredComplex_mem hR hy
  have hrR : r < R := hr ▸ mem_ball_zero_iff.mp hw
  have hw₀ : w ≠ 0 := by
    intro h
    have h₁ : y.1 - 1 = 0 := congrArg Complex.re h
    linarith [hy.1.1.2]
  have hr₀ : 0 < r := hr ▸ norm_pos_iff.mpr hw₀
  let e := r⁻¹ • w
  have he : ‖e‖ = 1 := by
    rw [norm_smul, hr, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hr₀), inv_mul_cancel₀ hr₀.ne']
  let z (t : ℝ) := t • e
  have hzr : z r = w := by rw [show z r = r • r⁻¹ • w from rfl, smul_smul, mul_inv_cancel₀ hr₀.ne', one_smul]
  have hz₀ : z 0 = 0 := zero_smul _ _
  have hzt (t : ℝ) (ht : t ∈ Icc (0 : ℝ) r) : ‖z t‖ = t := by
    simp [z, he, Real.norm_eq_abs, abs_of_nonneg ht.1]
  have hzb (t : ℝ) (ht : t ∈ Icc (0 : ℝ) r) : z t ∈ ball 0 R :=
    mem_ball_zero_iff.mpr ((hzt t ht).trans_lt (ht.2.trans_lt hrR))
  let γ₁ (t : ℝ) := a + 1 + (deriv f (z t)).re + (3 / 2 : ℝ) * (t * e.re)
  let γ₂ (t : ℝ) := a + 1 - (deriv f (z t)).im + (3 / 2 : ℝ) * (t * e.im)
  let d₁ (t : ℝ) := (deriv (deriv f) (z t) * e).re + (3 / 2 : ℝ) * e.re
  let d₂ (t : ℝ) := -(deriv (deriv f) (z t) * e).im + (3 / 2 : ℝ) * e.im
  have hdf := hf.deriv isOpen_ball
  have hddf := hdf.deriv isOpen_ball
  have htest (t : ℝ) (ht : t ∈ Icc (0 : ℝ) r) :
      DifferentiableAt ℂ (deriv f) (0 + t • e) := by
    rw [zero_add]
    exact hdf.differentiableAt (isOpen_ball.mem_nhds (hzb t ht))
  have h₁ (t : ℝ) (ht : t ∈ Icc (0 : ℝ) r) : HasDerivAt γ₁ (d₁ t) t := by
    simpa [γ₁, d₁, z, Pi.add_def] using (((real_line_partial (htest t ht)).const_add (a + 1)).add
      (((hasDerivAt_id t).mul_const e.re).const_mul (3 / 2 : ℝ)))
  have h₂ (t : ℝ) (ht : t ∈ Icc (0 : ℝ) r) : HasDerivAt γ₂ (d₂ t) t := by
    simpa [γ₂, d₂, z, sub_eq_add_neg, Pi.add_def] using (((imaginary_line_partial (htest t ht)).neg.const_add
      (a + 1)).add (((hasDerivAt_id t).mul_const e.im).const_mul (3 / 2 : ℝ)))
  have hCont : ContinuousOn (fun t ↦ deriv (deriv f) (z t) * e) (Icc 0 r) :=
    (hddf.continuousOn.comp (by dsimp [z]; fun_prop) hzb).mul continuousOn_const
  have hi₁ : IntervalIntegrable d₁ volume 0 r :=
    ((continuous_re.comp_continuousOn hCont).add continuousOn_const).intervalIntegrable_of_Icc hr₀.le
  have hi₂ : IntervalIntegrable d₂ volume 0 r :=
    ((continuous_im.comp_continuousOn hCont).neg.add continuousOn_const).intervalIntegrable_of_Icc hr₀.le
  have hFTC₁ := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun t ht ↦ h₁ t (uIcc_of_le hr₀.le ▸ ht)) hi₁
  have hFTC₂ := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun t ht ↦ h₂ t (uIcc_of_le hr₀.le ▸ ht)) hi₂
  have heR : r * e.re = y.1 - 1 := by
    simpa only [z, smul_re, smul_eq_mul, w, centeredComplex] using congrArg Complex.re hzr
  have heI : r * e.im = y.2 - 1 := by
    simpa only [z, smul_im, smul_eq_mul, w, centeredComplex] using congrArg Complex.im hzr
  rw [folded_gradient Mmin hR hd hf heq hy]
  refine ⟨γ₁, γ₂, d₁, d₂, hrR, ?_, ?_, ?_, ?_, hFTC₁.symm, hFTC₂.symm, hi₁, hi₂, ?_⟩
  · simp only [γ₁, hzr, w, heR]
  · simp only [γ₂, hzr, w, heI]
  · simp [γ₁, hz₀, hzero]
  · simp [γ₂, hz₀, hzero]
  intro t ht
  have hre := abs_re_le_norm (deriv (deriv f) (z t) * e)
  have him := abs_im_le_norm (deriv (deriv f) (z t) * e)
  rw [norm_mul, he, mul_one] at hre him
  have her := abs_re_le_norm e
  have hei := abs_im_le_norm e
  rw [he] at her hei
  refine ⟨z t, hzt t ht, hzb t ht, ?_, ?_⟩
  · dsimp [d₁]
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 3 / 2)]
    linarith
  · dsimp [d₂]
    refine (abs_add_le _ _).trans ?_
    rw [abs_neg, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 3 / 2)]
    linarith

/-- Supply the frozen continuation interface using the harmonic fold of the minimizer. -/
theorem Ch45PublishedMRZInputsWithoutWeyl.toInputs {a : ℝ} {Mmin : Ch45MinimizerAt a}
    (hPub : Ch45PublishedMRZInputsWithoutWeyl Mmin) : Ch45PublishedMRZAndWeylInputs Mmin where
  hInteriorDiff := hPub.hInteriorDiff
  hMRZ_subsingleton := hPub.hMRZ_subsingleton
  hHighProdOpen := hPub.hHighProdOpen
  hGradContOnOpen := hPub.hGradContOnOpen
  hGradLipOnSegment := hPub.hGradLipOnSegment
  hWeylDisk := by
    intro R hR hRh hq
    obtain ⟨h, hAnalytic, hEq, hTurn⟩ := hPub.exists_holomorphic_fold hR hRh hq
    have hDiff := hAnalytic.differentiableOn
    let c (y : ℝ × ℝ) := deriv (deriv h) (centeredComplex y)
    have hcenter (z : ℂ) : centeredComplex (1 + z.re, 1 + z.im) = z := by
      apply Complex.ext <;> simp [centeredComplex]
    have hc (z : ℂ) : c (1 + z.re, 1 + z.im) = deriv (deriv h) z :=
      congrArg (deriv (deriv h)) (hcenter z)
    let h₁₁ (y : ℝ × ℝ) := 3 / 2 + (c y).re
    let h₁₂ (y : ℝ × ℝ) := -(c y).im
    let h₂₂ (y : ℝ × ℝ) := 3 / 2 - (c y).re
    refine ⟨h, h₁₁, h₁₂, h₂₂, hDiff, fun z _ ↦ hTurn z, ?_, ?_⟩
    · intro z hz
      have hbound := folded_poisson_hessian_bound Mmin (by linarith : R ≤ 1) hDiff hEq hz
      have hnorm : √(tracelessModSq (h₁₁ (1 + z.re, 1 + z.im)) (h₁₂ (1 + z.re, 1 + z.im))) =
          ‖deriv (deriv h) z‖ := by
        simp [h₁₁, h₁₂, hc, tracelessModSq, Complex.norm_def, normSq_apply, pow_two]
      dsimp only
      rw [hnorm]
      refine ⟨?_, ?_, by linarith, by linarith⟩
      · dsimp [h₁₁, h₂₂]; ring
      · apply Complex.ext <;> simp [h₁₁, h₁₂, hc]
    · exact folded_radial_data Mmin hR hPub.hInteriorDiff hDiff hEq
        (quarter_turn_deriv_zero ((hAnalytic 0 (mem_ball_self hR)).differentiableAt) hTurn)

/-- The concrete half-disk continuation and onset bound, with the critical diagonal's
integration and curvature conditions as in the scalar onset theorem. -/
theorem ch45_onset_upper_bound_without_hWeylDisk
    (M : Ch2OriginalModel) (haStar : 0 < kappa (sSup (paidSWChordSums M.v)))
    (hS0 : 0 < sSup (paidSWChordSums M.v))
    (hS1 : sSup (paidSWChordSums M.v) ≤ Real.sqrt (2 / 3))
    (hUpperSlope : ∀ x y : ℝ × ℝ, x ∈ unitClosedSquare → y ∈ unitClosedSquare →
      x.1 ≤ y.1 → x.2 ≤ y.2 →
      M.v (kappa (sSup (paidSWChordSums M.v))) y - M.v (kappa (sSup (paidSWChordSums M.v))) x ≤
        (kappa (sSup (paidSWChordSums M.v)) + 1) * ((y.1 - x.1) + (y.2 - x.2)))
    (hPub : Ch45PublishedMRZInputsWithoutWeyl (Ch45MinimizerAt.ofCh2OriginalModel M haStar hUpperSlope))
    (hDiagonal :
      let S := sSup (paidSWChordSums M.v)
      let aStar := kappa S
      let g (t : ℝ) := M.v aStar (t, t)
      let g₁ (t : ℝ) := if t ≤ S / 2 then 0 else if 1 ≤ t then 2 * (aStar + 1) else deriv g t
      let g₂ (t : ℝ) := if t ≤ S / 2 then 0 else if 1 ≤ t then 3 else deriv (deriv g) t
      neQuarterDisk (1 / 2) ⊆ highProductRegion (M.v aStar) aStar →
      (g₁ 1 - g₁ (S / 2) = ∫ t in (S / 2)..1, g₂ t) ∧
      IntervalIntegrable g₂ volume (S / 2) 1 ∧
      (∀ t ∈ Icc (S / 2) (1 - ch4UpperBoundL), g₂ t ≤ 6) ∧
      (∀ t ∈ Icc (1 - ch4UpperBoundL) 1,
        g₂ t ≤ 6 - 2 * ((3 / 2 : ℝ) * (1 - 8 * (1 - t) ^ 2)))) :
    let S := sSup (paidSWChordSums M.v)
    let aStar := kappa S
    1 / 2 ≤ neMaxRadius (M.v aStar) aStar ∧
    ch4LowerBoundS ≤ S ∧ aStar ≤ ch4UpperBoundA ∧ aStar < 1100358 / 1000000 := by
  intro S aStar
  let Mmin := Ch45MinimizerAt.ofCh2OriginalModel M haStar hUpperSlope
  have hDisk := ch45_first_exit_forces_neMaxRadius_ge_half Mmin hPub.toInputs
  obtain ⟨hFTC, hInt, hB₁, hB₂⟩ := hDiagonal hDisk.2.2.2
  let g (t : ℝ) := M.v aStar (t, t)
  let g₁ (t : ℝ) := if t ≤ S / 2 then 0 else if 1 ≤ t then 2 * (aStar + 1) else deriv g t
  let g₂ (t : ℝ) := if t ≤ S / 2 then 0 else if 1 ≤ t then 3 else deriv (deriv g) t
  have hSlt : S / 2 < 1 := by
    have hs : Real.sqrt (2 / 3) < 2 := (Real.sqrt_lt' (by norm_num)).mpr (by norm_num)
    linarith [hS1.trans_lt hs]
  have hRes := ch4_onset_upper_bound_from_ne_disk (g' := g₁) (g'' := g₂)
    hS0 hS1 (rfl : aStar = kappa S) hFTC hInt
    (show g₁ (S / 2) ≤ 0 by simp [g₁]) (by simp [g₁, not_le.mpr hSlt]) hB₁ hB₂
  exact ⟨hDisk.2.2.1, hRes.2.1, hRes.2.2.1,
    hRes.2.2.1.trans_lt hRes.2.2.2.2.2⟩

end F06FormalEconLab.Ch4
