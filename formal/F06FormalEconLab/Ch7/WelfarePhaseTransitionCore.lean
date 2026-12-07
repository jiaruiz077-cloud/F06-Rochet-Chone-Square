import F06FormalEconLab.Ch7.WelfarePhaseTransitionDefs
import Mathlib.Analysis.Convex.Extrema

namespace F06FormalEconLab.Ch7
open MeasureTheory
open F06FormalEconLab.Ch2 F06FormalEconLab.Ch6

open Filter
open scoped Topology

private theorem square_open : IsOpen unitOpenSquare := isOpen_Ioo.prod isOpen_Ioo

private theorem square_subset : unitOpenSquare ⊆ unitClosedSquare :=
  Set.prod_mono Set.Ioo_subset_Icc_self Set.Ioo_subset_Icc_self

private theorem square_compact : IsCompact unitClosedSquare := isCompact_Icc.prod isCompact_Icc

private theorem sum_cont : Continuous coordSum := continuous_fst.add continuous_snd

private noncomputable def sumCLM : (ℝ × ℝ) →L[ℝ] ℝ :=
  ContinuousLinearMap.fst ℝ ℝ ℝ + ContinuousLinearMap.snd ℝ ℝ ℝ

private theorem cutoff_deriv {a : ℝ} (ha : 0 ≤ a) :
    HasDerivAt exclCutoff (-4 * (exclCutoff a)^2 / (2 + 3 * (exclCutoff a)^2)) a := by
  let t := exclCutoff a
  let r := Real.sqrt (4 * a^2 + 6)
  have hr : 0 < r := Real.sqrt_pos.2 (by positivity)
  have ht := (exclCutoff_spec_and_kappa_inv ha).1
  have hq := (exclCutoff_spec_and_kappa_inv ha).2.2.1
  have he : r = 3*t + 2*a := by dsimp [r, t, exclCutoff]; ring
  have h := ((((hasDerivAt_id a).pow 2).const_mul (4 : ℝ)).add_const 6)
  have hs := (Real.hasDerivAt_sqrt (show 4*a^2+6 ≠ 0 by positivity)).comp a h
  have hd := (hs.sub ((hasDerivAt_id a).const_mul (2 : ℝ))).div_const 3
  convert hd using 1
  · rfl
  change -4*t^2/(2+3*t^2) = ((1/(2*r))*(4*(2*a^(2-1)*1))-2*1)/3
  field_simp
  rw [he]
  norm_num at *
  change (3/2)*t^2 + 2*a*t = 1 at hq
  nlinarith only [congrArg (fun x : ℝ => 2*t*x) hq]

private theorem kappa_anti : StrictAntiOn kappa (Set.Ioi 0) := by
  intro x hx y hy hxy
  change 0 < x at hx
  have hp := one_div_lt_one_div_of_lt (show 0 < 2*x by positivity)
    (show 2*x < 2*y by linarith)
  unfold kappa
  linarith

private theorem cutoff_anti : StrictAntiOn exclCutoff (Set.Ici 0) := by
  intro a ha b hb hab
  obtain ⟨ht, _, _, hka⟩ := exclCutoff_spec_and_kappa_inv ha
  obtain ⟨hu, _, _, hkb⟩ := exclCutoff_spec_and_kappa_inv hb
  by_contra! h
  have hh := kappa_anti.antitoneOn ht hu h
  change kappa (exclCutoff b) ≤ kappa (exclCutoff a) at hh
  rw [hka, hkb] at hh
  exact hab.not_ge hh

private theorem onset_bounds (M : Ch2OriginalModel) :
    let S := sSup (paidSWChordSums M.v)
    0 < S ∧ S < 1 ∧ 0 < kappa S ∧ exclCutoff (kappa S) = S := by
  dsimp only
  obtain ⟨h0, h1, ha, _⟩ := unique_critical_threshold_of_rochet_chone M
  have hp : 0 < kappa (sSup (paidSWChordSums M.v)) := by linarith
  refine ⟨h0, h1.trans ((by simpa using Real.sqrt_lt_sqrt (by norm_num) (show (2:ℝ)/3 < 1 by norm_num))), hp, ?_⟩
  obtain ⟨ht, _, _, hk⟩ := exclCutoff_spec_and_kappa_inv hp.le
  exact kappa_anti.injOn ht h0 hk

private theorem onset_continuation (M : Ch2OriginalModel) :
    let S := sSup (paidSWChordSums M.v)
    ∀ a, kappa S ≤ a → ∀ y ∈ unitClosedSquare,
      M.v a y = continuationProfile (kappa S) a S (M.v (kappa S)) y := by
  dsimp only
  intro a ha y hy
  have h := (ch6_onset_iff_triangular_zeroSet_and_marginal_profit_excess M).1
  rw [h a ha y hy]
  unfold continuationProfile
  split_ifs with hs
  · rfl
  · rw [h _ le_rfl y hy, continuationProfile, ite_eq_right hs]
    ring

/-- 1. Ch. 7 p. 24: Concrete 2D welfare balance `Π + C + D = a^2 + a + 1/3` and Euler scaling identity
`Π(a) = Cost(a) = (1/2) GrossRevenue(a)` for all `a > 0` derived directly from `M : Ch2OriginalModel`. -/
theorem ch7_welfare_decomposition_and_euler_profit_eq_cost
    (M : Ch2OriginalModel) {a : ℝ} (ha : 0 < a) :
    rcFirstVarOn unitOpenSquare a (M.v a) (M.v a) = 0 ∧
    rcProfit a (M.v a) = rcCost (M.v a) ∧
    rcGrossRevenue a (M.v a) = 2 * rcProfit a (M.v a) ∧
    rcGrossRevenue a (M.v a) - rcCost (M.v a) = rcProfit a (M.v a) ∧
    rcProfit a (M.v a) + rcConsumerSurplus (M.v a) + rcDeadweightLoss a (M.v a) =
      firstBestSurplus a := by
  let u := M.v a
  let Q := unitOpenSquare
  let F := rcFirstVarOn Q a u u
  have hscale (c : ℝ) (hc : 0 ≤ c) : 0 ≤ c * F - F := by
    let w : ℝ × ℝ → ℝ := fun y => c * u y
    have hcv : ConvexOn ℝ unitClosedSquare w := (M.hConv a ha).smul hc
    have hct : ContinuousOn w unitClosedSquare := (M.hCont a ha).const_mul c
    have hl : IsLipschitzOnSquare w := by
      obtain ⟨L, hL, hLip⟩ := M.hLip a ha
      refine ⟨c*L, mul_nonneg hc hL, fun x hx y hy => ?_⟩
      simp only [w, ← mul_sub, abs_mul, abs_of_nonneg hc, mul_assoc]
      exact mul_le_mul_of_nonneg_left (hLip x hx y hy) hc
    have hv := (ch6_l2_grad_lipschitz_and_profit_envelope_deriv M).1 ha w hcv hct hl
      (fun y hy => mul_nonneg hc (M.hNonneg a ha y hy))
    have he : rcFirstVarOn Q a u w = c * F := by
      unfold F rcFirstVarOn
      rw [← integral_const_mul]
      apply integral_congr_ae
      filter_upwards [M.hRademacher u (M.hConv a ha) (M.hCont a ha) (M.hLip a ha)] with y hy
      have hd : fderiv ℝ w y = c • fderiv ℝ u y :=
        (hy.hasFDerivAt.const_mul c).fderiv
      simp only [rcFirstVarIntegrand, grad2D, hd, smul_apply, smul_eq_mul, w]
      ring
    change 0 ≤ rcFirstVarOn Q a u w - F at hv
    rwa [he] at hv
  have hF : F = 0 := by linarith [hscale (1/2) (by norm_num), hscale (3/2) (by norm_num)]
  have hI := M.hRCIntegrable Q Set.Subset.rfl square_open.measurableSet a ha.le
    u u (M.hConv a ha) (M.hCont a ha) (M.hLip a ha)
    (M.hConv a ha) (M.hCont a ha) (M.hLip a ha)
  let g := fun y : ℝ × ℝ => ((a+y.1)^2+(a+y.2)^2)/2
  have hg : IntegrableOn g Q volume :=
    ((((continuous_const.add continuous_fst).pow 2).add
      ((continuous_const.add continuous_snd).pow 2)).div_const 2).continuousOn.integrableOn_compact
        square_compact |>.mono_set square_subset
  have hP : IntegrableOn (rcProfitIntegrand a u) Q volume := by
    apply (hg.sub hI.1).congr
    exact Filter.Eventually.of_forall fun y => by
      simp only [Pi.sub_apply, g, rcProfitIntegrand, rcIntegrand, sqDist2D]
      ring
  have hC : rcCost u = rcProfit a u := by
    rw [rcCost, ← integral_const_mul, rcProfit, ← add_zero (∫ y in Q, rcProfitIntegrand a u y),
      ← hF]
    unfold F rcFirstVarOn
    rw [← integral_add hP hI.2.2.2.1]
    exact integral_congr_ae (Filter.Eventually.of_forall fun y => by
      unfold rcFirstVarIntegrand rcProfitIntegrand
      ring)
  have hR : rcGrossRevenue a u = 2 * rcProfit a u := by
    unfold rcGrossRevenue
    calc
      _ = ∫ y in Q, (rcProfitIntegrand a u y + (rcProfitIntegrand a u y +
          rcFirstVarIntegrand a u u y)) := by
        exact integral_congr_ae (Filter.Eventually.of_forall fun y => by
          unfold rcFirstVarIntegrand rcProfitIntegrand
          ring)
      _ = _ := by
        have h1 := integral_add (μ := volume.restrict Q) hP (hP.add hI.2.2.2.1)
        have h2 := integral_add (μ := volume.restrict Q) hP hI.2.2.2.1
        simp only [Pi.add_apply] at h1
        rw [h1, h2]
        change rcProfit a u + (rcProfit a u + F) = _
        rw [hF]
        ring
  refine ⟨hF, hC.symm, hR, by rw [hC, hR]; ring, ?_⟩
  have hu : IntegrableOn u Q volume :=
    ((M.hCont a ha).integrableOn_compact square_compact).mono_set square_subset
  have hd : IntegrableOn (fun y => (1/2 : ℝ) * sqDist2D (a+y.1,a+y.2) (grad2D u y)) Q volume := by
    apply (hI.1.sub hu).congr
    exact Filter.Eventually.of_forall fun y => by
      simp only [Pi.sub_apply, rcIntegrand, sqDist2D]
      ring
  have hJ : rcConsumerSurplus u + rcDeadweightLoss a u = rochetChoneJ a u := by
    rw [rcConsumerSurplus, rcDeadweightLoss, ← integral_const_mul, ← integral_add hu hd]
    exact integral_congr_ae (Filter.Eventually.of_forall fun y => by
      unfold rcIntegrand sqDist2D
      ring)
  rw [add_assoc, hJ, (rcProfit_eq_firstBest_sub_rochetChoneJ_and_max M a u).2.1 hI.1]
  ring

private theorem square_ae_off (s : ℝ) :
    ∀ᵐ y ∂volume.restrict unitOpenSquare, coordSum y ≠ s := by
  have h : volume {y : ℝ × ℝ | coordSum y = s} = 0 := by
    change (volume.prod volume) _ = 0
    rw [Measure.prod_apply (isClosed_eq sum_cont continuous_const).measurableSet]
    have hs (x : ℝ) : Prod.mk x ⁻¹' {y : ℝ × ℝ | coordSum y = s} = {s-x} := by
      ext z
      change (x+z=s) ↔ z=s-x
      constructor <;> intro hz <;> linarith
    simp only [hs, measure_singleton, lintegral_zero]
  exact ae_restrict_of_ae (ae_iff.mpr (by simpa only [not_not] using h))

private theorem grad_nonneg (M : Ch2OriginalModel) {a : ℝ} (ha : 0 < a)
    {y : ℝ × ℝ} (hy : y ∈ unitOpenSquare) (hd : DifferentiableAt ℝ (M.v a) y) :
    0 ≤ (grad2D (M.v a) y).1 ∧ 0 ≤ (grad2D (M.v a) y).2 := by
  let clamp := fun x : ℝ => max 0 (min x 1)
  have hm : Monotone clamp := fun _ _ h => max_le_max_left _ (min_le_min_right _ h)
  have hb (x : ℝ) : clamp x ∈ Set.Icc 0 1 :=
    ⟨le_max_left _ _, max_le (by norm_num) (min_le_right _ _)⟩
  have he {x : ℝ} (hx : x ∈ Set.Ioo 0 1) : clamp =ᶠ[nhds x] id := by
    filter_upwards [isOpen_Ioo.mem_nhds hx] with z hz
    exact max_eq_right (by simpa [min_eq_left hz.2.le] using hz.1.le) |>.trans (min_eq_left hz.2.le)
  have hD₁ : HasDerivAt (fun x : ℝ => (x,y.2)) (1,0) y.1 := by
    simpa using (hasDerivAt_id y.1).prodMk (hasDerivAt_const y.1 y.2)
  have hD₂ : HasDerivAt (fun x : ℝ => (y.1,x)) (0,1) y.2 := by
    simpa using (hasDerivAt_const y.2 y.1).prodMk (hasDerivAt_id y.2)
  have h₁ := hd.hasFDerivAt.comp_hasDerivAt y.1 hD₁
  have h₂ := hd.hasFDerivAt.comp_hasDerivAt y.2 hD₂
  have e₁ : (fun x => M.v a (clamp x,y.2)) =ᶠ[nhds y.1] (M.v a ∘ fun x => (x,y.2)) := by
    filter_upwards [he hy.1] with x hx
    simp [hx]
  have e₂ : (fun x => M.v a (y.1,clamp x)) =ᶠ[nhds y.2] (M.v a ∘ fun x => (y.1,x)) := by
    filter_upwards [he hy.2] with x hx
    simp [hx]
  exact ⟨(h₁.congr_of_eventuallyEq e₁).nonneg_of_monotone (fun x z hxz =>
    M.hMono a ha (clamp x,y.2) (clamp z,y.2) ⟨hb x, (square_subset hy).2⟩
      ⟨hb z, (square_subset hy).2⟩ (hm hxz) le_rfl),
    (h₂.congr_of_eventuallyEq e₂).nonneg_of_monotone (fun x z hxz =>
    M.hMono a ha (y.1,clamp x) (y.1,clamp z) ⟨(square_subset hy).1, hb x⟩
      ⟨(square_subset hy).1, hb z⟩ le_rfl (hm hxz))⟩

private theorem cutoff_zero_limit : Tendsto exclCutoff atTop (nhds 0) := by
  have hl : Tendsto (fun x : ℝ => (2*x)⁻¹) atTop (nhds 0) := by
    have h := (tendsto_inv_atTop_zero (𝕜 := ℝ)).const_mul (1/2 : ℝ)
    rw [mul_zero] at h
    exact h.congr (fun x => by simp [mul_inv_rev, div_eq_mul_inv, mul_comm])
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hl
  · filter_upwards [eventually_ge_atTop (0 : ℝ)] with x hx
    exact (exclCutoff_spec_and_kappa_inv hx).1.le
  · filter_upwards [eventually_ge_atTop (1 : ℝ)] with x hx
    have hx0 : 0 < x := by linarith
    rw [← one_div, le_div_iff₀ (show 0 < 2*x by positivity)]
    nlinarith [(exclCutoff_spec_and_kappa_inv hx0.le).2.2.1, sq_nonneg (exclCutoff x)]

private theorem cutoff_product_limit :
    Tendsto (fun x : ℝ => x * exclCutoff x) atTop (nhds (1/2)) := by
  have h := tendsto_const_nhds (x := (1/2 : ℝ)) |>.sub
    ((cutoff_zero_limit.pow 2).const_mul (3/4 : ℝ))
  simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero, sub_zero] at h
  apply h.congr'
  filter_upwards [eventually_ge_atTop (0 : ℝ)] with x hx
  linarith [(exclCutoff_spec_and_kappa_inv hx).2.2.1]

/-- 2. Ch. 7 §7.1: Universal centered allocation generator `q_a(y) = (a e + Z(y))_+` a.e. on `Q`,
exact supercritical three-regime areas `t_a^2/2`, `(S_*^2 - t_a^2)/2`, `1 - S_*^2/2`, exact left tail
`Pr(Z_i < -z) = t_z^2 / 2 ~ 1/(8 z^2)` for `z > a_*`, and equal-quantity diagonal buyer density. -/
theorem ch7_supercritical_exact_continuation_and_universal_Z_generator
    (M : Ch2OriginalModel) :
    let SStar := sSup (paidSWChordSums M.v)
    let aStar := kappa SStar
    (∀ a : ℝ, aStar ≤ a →
      (∀ y ∈ unitClosedSquare, M.v a y = continuationProfile aStar a SStar (M.v aStar) y) ∧
      (∀ᵐ y ∂(volume.restrict unitOpenSquare),
        grad2D (M.v a) y =
          (max (a + (universalCenteredAlloc M y).1) 0,
           max (a + (universalCenteredAlloc M y).2) 0)) ∧
      volume {y ∈ unitOpenSquare | coordSum y < exclCutoff a} =
        ENNReal.ofReal ((exclCutoff a) ^ 2 / 2) ∧
      volume {y ∈ unitOpenSquare | exclCutoff a < coordSum y ∧ coordSum y < SStar} =
        ENNReal.ofReal ((SStar ^ 2 - (exclCutoff a) ^ 2) / 2) ∧
      volume {y ∈ unitOpenSquare | SStar < coordSum y} =
        ENNReal.ofReal (1 - SStar ^ 2 / 2)) ∧
    (∀ z : ℝ, aStar < z →
      volume {y ∈ unitOpenSquare | (universalCenteredAlloc M y).1 < -z} =
        ENNReal.ofReal ((exclCutoff z) ^ 2 / 2) ∧
      volume {y ∈ unitOpenSquare | (universalCenteredAlloc M y).2 < -z} =
        ENNReal.ofReal ((exclCutoff z) ^ 2 / 2)) ∧
    Filter.Tendsto (fun z : ℝ => z ^ 2 * ((exclCutoff z) ^ 2 / 2)) Filter.atTop (nhds (1 / 8)) ∧
    (∀ a p : ℝ, aStar < a → p ∈ Set.Ioo 0 (a - aStar) →
      HasDerivAt (fun x => (exclCutoff (a - x)) ^ 2 / 2)
        (4 * (exclCutoff (a - p)) ^ 3 / (2 + 3 * (exclCutoff (a - p)) ^ 2)) p) := by
  dsimp only
  let S := sSup (paidSWChordSums M.v)
  let A := kappa S
  obtain ⟨hS, hS1, hA, hcut⟩ := onset_bounds M
  change 0 < A at hA
  change exclCutoff A = S at hcut
  let Z := universalCenteredAlloc M
  have hT (t : ℝ) : IsOpen (swOpenTriangle t) :=
    square_open.inter (isOpen_lt sum_cont continuous_const)
  have hE : IsOpen (swOpenExterior S) :=
    square_open.inter (isOpen_lt continuous_const sum_cont)
  have hcutle {a : ℝ} (ha : A ≤ a) : exclCutoff a ≤ S :=
    hcut ▸ cutoff_anti.antitoneOn hA.le (hA.le.trans ha) ha
  have hsign {s a : ℝ} (hs : 0 < s) (ha : 0 ≤ a) :
      s < exclCutoff a ↔ a < kappa s := by
    have h := exclCutoff_spec_and_kappa_inv ha
    constructor
    · intro he
      rw [← h.2.2.2]
      exact kappa_anti hs h.1 he
    · intro he
      by_contra! hn
      exact he.not_ge (h.2.2.2 ▸ kappa_anti.antitoneOn h.1 hs hn)
  have hdz := M.hRademacher _ (M.hConv A hA) (M.hCont A hA) (M.hLip A hA)
  have hn {a : ℝ} (ha : A ≤ a) :
      ∀ᵐ y ∂volume.restrict unitOpenSquare,
        grad2D (M.v a) y = (max (a + (Z y).1) 0, max (a + (Z y).2) 0) := by
    have ha0 := hA.trans_le ha
    filter_upwards [hdz, ae_restrict_mem square_open.measurableSet, square_ae_off S] with y hd hy hne
    rcases lt_or_gt_of_ne hne with hs | hs
    · have he : M.v a =ᶠ[nhds y] fun z => innerProfile a (coordSum z) := by
        filter_upwards [(hT S).mem_nhds (show y ∈ swOpenTriangle S from ⟨hy,hs⟩)] with z hz
        rw [onset_continuation M a ha z (square_subset hz.1), continuationProfile, ite_eq_left hz.2.le]
      have hg := ((innerProfile_hasDerivAt_and_convex ha0.le).1 (coordSum y)).hasFDerivAt.comp y
        (show HasFDerivAt coordSum sumCLM y from sumCLM.hasFDerivAt)
      have hss : 0 < coordSum y := add_pos hy.1.1 hy.2.1
      have hb : F06FormalEconLab.Ch3.ch3BandSlope (coordSum y) = -kappa (coordSum y) := by
        unfold F06FormalEconLab.Ch3.ch3BandSlope kappa
        ring
      have hh : innerProfileDeriv a (coordSum y) = max (a - kappa (coordSum y)) 0 := by
        rcases lt_trichotomy (coordSum y) (exclCutoff a) with hlt | heq | hgt
        · rw [innerProfileDeriv, ite_eq_left hlt.le, max_eq_right (by linarith [(hsign hss ha0.le).1 hlt])]
        · rw [heq, innerProfileDeriv, ite_eq_left le_rfl,
            (exclCutoff_spec_and_kappa_inv ha0.le).2.2.2, sub_self, max_self]
        · have hk := kappa_anti (exclCutoff_spec_and_kappa_inv ha0.le).1 hss hgt
          change kappa (coordSum y) < kappa (exclCutoff a) at hk
          rw [(exclCutoff_spec_and_kappa_inv ha0.le).2.2.2] at hk
          rw [innerProfileDeriv, ite_eq_right hgt.not_ge, max_eq_left (sub_nonneg.mpr hk.le)]
          unfold kappa
          ring
      rw [grad2D, (hg.congr_of_eventuallyEq he).fderiv]
      simp [sumCLM, Z, universalCenteredAlloc, show coordSum y ≤ sSup (paidSWChordSums M.v) from hs.le, hb, hh, sub_eq_add_neg]
    · let L := fun z => (a-A)*(coordSum z-S) + innerProfile a S - innerProfile A S
      have he : M.v a =ᶠ[nhds y] fun z => M.v A z + L z := by
        filter_upwards [hE.mem_nhds (show y ∈ swOpenExterior S from ⟨hy,hs⟩)] with z hz
        rw [onset_continuation M a ha z (square_subset hz.1), continuationProfile, ite_eq_right hz.2.not_ge]
        dsimp [L]; ring
      have hL : HasFDerivAt L ((a-A) • sumCLM) y :=
        (((show HasFDerivAt coordSum sumCLM y from sumCLM.hasFDerivAt).sub_const S).const_mul
          (a-A)).add_const _ |>.sub_const _
      obtain ⟨hg₁,hg₂⟩ := grad_nonneg M hA hy hd
      simp only [grad2D] at hg₁ hg₂
      rw [grad2D, ((hd.hasFDerivAt.add hL).congr_of_eventuallyEq he).fderiv]
      simp [sumCLM, Z, universalCenteredAlloc,
        show ¬ coordSum y ≤ sSup (paidSWChordSums M.v) from hs.not_ge, grad2D]
      change _ = max (a + (fderiv ℝ (M.v A) y (1,0) - A)) 0 ∧
        _ = max (a + (fderiv ℝ (M.v A) y (0,1) - A)) 0
      rw [max_eq_left (by linarith : 0 ≤ a + (fderiv ℝ (M.v A) y (1,0) - A)),
        max_eq_left (by linarith : 0 ≤ a + (fderiv ℝ (M.v A) y (0,1) - A))]
      constructor <;> ring
  have hArea {t : ℝ} (ht : 0 < t) (htS : t ≤ S) :
      volume {y ∈ unitOpenSquare | t < coordSum y ∧ coordSum y < S} =
          ENNReal.ofReal ((S^2-t^2)/2) := by
    have he : {y ∈ unitOpenSquare | t < coordSum y ∧ coordSum y < S} =ᵐ[volume]
        swOpenTriangle S \ swOpenTriangle t := by
      have hq := (ae_restrict_iff' square_open.measurableSet).mp (square_ae_off t)
      filter_upwards [hq] with y hy
      by_cases h : y ∈ unitOpenSquare
      · have hn' := hy h
        simp only [swOpenTriangle, Set.mem_ofPred_eq, Set.mem_sdiff, h, true_and]
        constructor <;> intro hh
        · exact ⟨hh.2, hh.1.not_gt⟩
        · exact ⟨lt_of_le_of_ne (le_of_not_gt hh.2) hn'.symm, hh.1⟩
      · simp [swOpenTriangle, h]
    rw [measure_congr he, measure_sdiff
      (show swOpenTriangle t ⊆ swOpenTriangle S from fun _ hy => ⟨hy.1, hy.2.trans_le htS⟩)
      (hT t).measurableSet.nullMeasurableSet,
      (volume_swChord_zero_and_triangle_area hS hS1).2.1,
      (volume_swChord_zero_and_triangle_area ht (htS.trans_lt hS1)).2.1,
      ← ENNReal.ofReal_sub _ (show 0 ≤ t^2/2 by positivity)]
    · congr 1; ring
    · rw [(volume_swChord_zero_and_triangle_area ht (htS.trans_lt hS1)).2.1]
      exact ENNReal.ofReal_ne_top
  have hOuter : volume (swOpenExterior S) = ENNReal.ofReal (1-S^2/2) := by
    have he : swOpenExterior S =ᵐ[volume] unitOpenSquare \ swOpenTriangle S := by
      have hq := (ae_restrict_iff' square_open.measurableSet).mp (square_ae_off S)
      filter_upwards [hq] with y hy
      by_cases h : y ∈ unitOpenSquare
      · have hn' := hy h
        simp [swOpenExterior, swOpenTriangle, h, lt_iff_le_and_ne, ne_comm, hn']
      · simp [swOpenExterior, swOpenTriangle, h]
    rw [measure_congr he, measure_sdiff (show swOpenTriangle S ⊆ unitOpenSquare from fun _ hy => hy.1)
      (hT S).measurableSet.nullMeasurableSet,
      (volume_swChord_zero_and_triangle_area hS hS1).2.1]
    · have hq : volume unitOpenSquare = 1 := by
        simp [unitOpenSquare, Measure.volume_eq_prod, Measure.prod_prod, Real.volume_Ioo]
      rw [hq, ← ENNReal.ofReal_one, ← ENNReal.ofReal_sub _ (show 0 ≤ (sSup (paidSWChordSums M.v))^2/2 by positivity)]
    · rw [(volume_swChord_zero_and_triangle_area hS hS1).2.1]
      exact ENNReal.ofReal_ne_top
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro a ha
    have ht := (exclCutoff_spec_and_kappa_inv (hA.le.trans ha)).1
    exact ⟨onset_continuation M a ha, hn ha,
      (volume_swChord_zero_and_triangle_area ht ((hcutle ha).trans_lt hS1)).2.1,
      hArea ht (hcutle ha), hOuter⟩
  · intro z hz
    change A < z at hz
    have hz0 := hA.trans hz
    have ht := (exclCutoff_spec_and_kappa_inv hz0.le).1
    have h := (volume_swChord_zero_and_triangle_area ht ((hcutle hz.le).trans_lt hS1)).2.1
    have haep :
        ∀ᵐ y ∂volume, y ∈ unitOpenSquare →
          ((Z y).1 < -z ↔ coordSum y < exclCutoff z) ∧
          ((Z y).2 < -z ↔ coordSum y < exclCutoff z) := by
      rw [← ae_restrict_iff' square_open.measurableSet]
      filter_upwards [hdz, ae_restrict_mem square_open.measurableSet] with y hd hy
      by_cases hs : coordSum y ≤ S
      · simp only [Z, universalCenteredAlloc, ite_eq_left (show coordSum y ≤ sSup (paidSWChordSums M.v) from hs)]
        have hb : F06FormalEconLab.Ch3.ch3BandSlope (coordSum y) = -kappa (coordSum y) := by
          unfold F06FormalEconLab.Ch3.ch3BandSlope kappa
          ring
        have he := hsign (add_pos hy.1.1 hy.2.1) hz0.le
        change coordSum y < exclCutoff z ↔ z < kappa (coordSum y) at he
        simp [hb, neg_lt_neg_iff, he]
      · obtain ⟨h1,h2⟩ := grad_nonneg M hA hy hd
        simp [Z, universalCenteredAlloc, show ¬ coordSum y ≤ sSup (paidSWChordSums M.v) from hs,
          show ¬ coordSum y < exclCutoff z from fun h => hs (h.le.trans (hcutle hz.le))]
        change A ≤ (grad2D (M.v A) y).1 + z ∧ A ≤ (grad2D (M.v A) y).2 + z
        constructor <;> linarith
    constructor <;> rw [← h] <;> apply measure_congr <;>
      filter_upwards [haep] with y hy
    · exact ⟨fun h => ⟨h.1,(hy h.1).1.mp h.2⟩, fun h => ⟨h.1,(hy h.1).1.mpr h.2⟩⟩
    · exact ⟨fun h => ⟨h.1,(hy h.1).2.mp h.2⟩, fun h => ⟨h.1,(hy h.1).2.mpr h.2⟩⟩
  · convert (cutoff_product_limit.pow 2).div_const (2 : ℝ) using 1
    · ext; ring
    · norm_num
  · intro a p _ hp
    have h := (cutoff_deriv (hA.le.trans (show A ≤ a-p by linarith [hp.2]))).comp p
      ((hasDerivAt_id p).const_sub a)
    convert ((h.pow 2).div_const (2 : ℝ)) using 1
    · rfl
    · simp only [Nat.cast_ofNat, Nat.reduceSubDiff, pow_one, Function.comp_apply]
      ring

open Lean in
local elab "ch6Local%" n:ident : term =>
  return mkConst (mkPrivateNameCore `F06FormalEconLab.Ch6.MarginalProfitCore
    (`F06FormalEconLab.Ch6 ++ n.getId))

private theorem profile_parameter_deriv {a s : ℝ} (ha : 0 < a) :
    HasDerivAt (fun c => innerProfile c s) (max (s-exclCutoff a) 0) a := by
  let t := exclCutoff a
  have ht := (exclCutoff_spec_and_kappa_inv ha.le).1
  have hk := (exclCutoff_spec_and_kappa_inv ha.le).2.2.2
  have hd := cutoff_deriv ha.le
  let g := fun c : ℝ => c*(s-exclCutoff c) + 3/8*(s^2-(exclCutoff c)^2) -
    1/2 * (Real.log s - Real.log (exclCutoff c))
  have hg : HasDerivAt g (s-t) a := by
    have h := (((hasDerivAt_id a).mul (hd.const_sub s)).add
        (((hd.pow 2).const_sub (s^2)).const_mul (3/8 : ℝ))).sub
        ((((Real.hasDerivAt_log ht.ne').comp a hd).const_sub (Real.log s)).const_mul (1/2 : ℝ))
    convert h using 1
    · rfl
    · simp only [id_eq, Nat.cast_ofNat, Nat.reduceSubDiff, pow_one]
      change s-t = 1*(s-t) + a*(-(-4*t^2/(2+3*t^2))) +
        (3/8)*(-(2*t*(-4*t^2/(2+3*t^2)))) -
        (1/2)*(-(t⁻¹*(-4*t^2/(2+3*t^2))))
      change kappa t = a at hk
      rw [← hk]
      unfold kappa
      have ht' : t ≠ 0 := ht.ne'
      field_simp
      ring
  have he {c : ℝ} (hc : 0 < c) (hs : exclCutoff c < s) : innerProfile c s = g c := by
    rw [innerProfile, ite_eq_right hs.not_ge, Real.log_div (lt_trans (exclCutoff_spec_and_kappa_inv hc.le).1 hs).ne'
      (exclCutoff_spec_and_kappa_inv hc.le).1.ne']
  rcases lt_trichotomy s t with hlt | heq | hgt
  · rw [max_eq_right (sub_nonpos.mpr hlt.le)]
    apply (hasDerivAt_const a (0 : ℝ)).congr_of_eventuallyEq
    filter_upwards [hd.continuousAt (Ioi_mem_nhds hlt)] with c hc
    exact ite_eq_left hc.le
  · rw [show s - exclCutoff a = 0 by exact sub_eq_zero.mpr heq, max_self]
    have hg0 : HasDerivAt g 0 a := sub_eq_zero.mpr heq ▸ hg
    have hGa : g a = 0 := by simp [g, heq, t]
    let L := {c : ℝ | s ≤ exclCutoff c}
    let R := {c : ℝ | exclCutoff c < s}
    have hL : HasDerivWithinAt (fun c => innerProfile c s) 0 L a :=
      (hasDerivAt_const a (0 : ℝ)).hasDerivWithinAt.congr
        (fun c hc => ite_eq_left hc) (ite_eq_left heq.le)
    have hR : HasDerivWithinAt (fun c => innerProfile c s) 0 R a := by
      apply hg0.hasDerivWithinAt.congr_of_eventuallyEq
      · filter_upwards [eventually_mem_nhdsWithin, nhdsWithin_le_nhds (Ioi_mem_nhds ha)] with c hc hcp
        exact he hcp hc
      · rw [hGa]; exact ite_eq_left heq.le
    have hu : L ∪ R = Set.univ := by ext c; simp [L,R,le_or_gt]
    simpa [hu] using hL.union hR
  · rw [max_eq_left (sub_nonneg.mpr hgt.le)]
    apply hg.congr_of_eventuallyEq
    filter_upwards [Ioi_mem_nhds ha, hd.continuousAt (Iio_mem_nhds hgt)] with c hc hsc
    exact he hc hsc

private theorem cutoff_integral {a b s : ℝ} (ha : 0 < a) (hab : a ≤ b) :
    innerProfile b s - innerProfile a s = (∫ c in a..b, max (s-exclCutoff c) 0) := by
  symm
  apply intervalIntegral.integral_eq_sub_of_hasDerivAt
  · rw [Set.uIcc_of_le hab]
    exact fun c hc => profile_parameter_deriv (ha.trans_le hc.1)
  · exact ((continuous_const.sub (by unfold exclCutoff; fun_prop : Continuous exclCutoff)).max
      continuous_const).intervalIntegrable _ _

private theorem utility_increment (M : Ch2OriginalModel) :
    let S := sSup (paidSWChordSums M.v)
    ∀ a b, kappa S ≤ a → a ≤ b → ∀ y ∈ unitClosedSquare,
      M.v b y - M.v a y = (∫ c in a..b, max (coordSum y-exclCutoff c) 0) := by
  dsimp only
  let S := sSup (paidSWChordSums M.v)
  let A := kappa S
  obtain ⟨_,_,hA,hcut⟩ := onset_bounds M
  change exclCutoff A = S at hcut
  intro a b ha hab y hy
  rw [onset_continuation M a ha y hy, onset_continuation M b (ha.trans hab) y hy]
  unfold continuationProfile
  split_ifs with hs
  · exact cutoff_integral (hA.trans_le ha) hab
  · have hS (c : ℝ) (hc : c ∈ Set.Icc a b) : exclCutoff c ≤ S :=
      hcut ▸ cutoff_anti.antitoneOn hA.le (hA.le.trans (ha.trans hc.1)) (ha.trans hc.1)
    have hi : (∫ c in a..b, max (coordSum y-exclCutoff c) 0) =
        (∫ c in a..b, ((coordSum y-S) + max (S-exclCutoff c) 0)) := by
      apply intervalIntegral.integral_congr
      rw [Set.uIcc_of_le hab]
      intro c hc
      dsimp only
      rw [max_eq_left (sub_nonneg.mpr (hS c hc)), max_eq_left (by linarith [hS c hc, lt_of_not_ge hs])]
      ring
    have hcont : Continuous exclCutoff := by unfold exclCutoff; fun_prop
    have hci : IntervalIntegrable (fun c => max (S-exclCutoff c) 0) volume a b :=
      ((continuous_const.sub hcont).max continuous_const).intervalIntegrable _ _
    rw [hi, intervalIntegral.integral_add (continuous_const.intervalIntegrable _ _) hci,
      intervalIntegral.integral_const, ← cutoff_integral (hA.trans_le ha) hab]
    simp only [smul_eq_mul]
    ring

private theorem triangle_sum_integral {S : ℝ} (hS : S < 1) {f : ℝ → ℝ} (hf : Continuous f) :
    (∫ y in swOpenTriangle S, f (coordSum y)) = ∫ s in Set.Ioo 0 S, s*f s := by
  have hq : (volume : Measure (ℝ × ℝ)).restrict (swOpenTriangle S) =
      (volume.restrict unitOpenSquare).restrict (coordSum ⁻¹' Set.Iio S) := by
    rw [Measure.restrict_restrict (measurableSet_Iio.preimage sum_cont.measurable)]
    congr 1
    ext y
    exact and_comm
  rw [← integral_map sum_cont.measurable.aemeasurable hf.aestronglyMeasurable, hq,
    ← Measure.restrict_map sum_cont.measurable measurableSet_Iio, (ch6Local% squareSumMap),
    restrict_withDensity measurableSet_Iio]
  have hc : Continuous (ch6Local% sumSlice) := (ch6Local% sumSliceContinuous)
  rw [integral_withDensity_eq_integral_toReal_smul (μ := volume.restrict (Set.Iio S))
    hc.measurable.ennreal_ofReal (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
  rw [← integral_indicator measurableSet_Iio, ← integral_indicator measurableSet_Ioo]
  apply integral_congr_ae
  refine Eventually.of_forall fun s => ?_
  by_cases hs : s < S
  · rw [Set.indicator_of_mem (show s ∈ Set.Iio S from hs)]
    have h1 : s < 1 := hs.trans hS
    have he : (ch6Local% sumSlice) s = s :=
      show min 1 s - max 0 (s-1) = s by rw [min_eq_right h1.le, max_eq_left (by linarith), sub_zero]
    rw [he]
    by_cases hp : 0 < s
    · rw [Set.indicator_of_mem (show s ∈ Set.Ioo 0 S from ⟨hp,hs⟩), ENNReal.toReal_ofReal hp.le, smul_eq_mul]
    · rw [Set.indicator_of_notMem (fun h : s ∈ Set.Ioo 0 S => hp h.1),
        ENNReal.ofReal_eq_zero.mpr (le_of_not_gt hp), ENNReal.toReal_zero, zero_smul]
  · rw [Set.indicator_of_notMem (show s ∉ Set.Iio S from hs),
      Set.indicator_of_notMem (fun h : s ∈ Set.Ioo 0 S => hs h.2)]

private theorem integrate_parameter {D : Set (ℝ × ℝ)} (hD : D ⊆ unitClosedSquare)
    {a b : ℝ} (hab : a ≤ b) {f : (ℝ × ℝ) × ℝ → ℝ} (hf : Continuous f) :
    (∫ y in D, (∫ c in a..b, f (y,c))) =
      (∫ c in a..b, ∫ y in D, f (y,c)) := by
  simp only [intervalIntegral.integral_of_le hab]
  have hi : IntegrableOn f (D ×ˢ Set.Ioc a b) (volume.prod volume) :=
    (hf.continuousOn.integrableOn_compact (square_compact.prod isCompact_Icc)).mono_set
      (Set.prod_mono hD Set.Ioc_subset_Icc_self)
  rw [← setIntegral_prod _ hi]
  have hj : IntegrableOn (fun z : ℝ × (ℝ × ℝ) => f (z.2,z.1)) (Set.Ioc a b ×ˢ D)
      (volume.prod volume) :=
    (hf.comp continuous_swap).continuousOn.integrableOn_compact (isCompact_Icc.prod square_compact)
      |>.mono_set (Set.prod_mono Set.Ioc_subset_Icc_self hD)
  rw [← setIntegral_prod _ hj]
  exact (setIntegral_prod_swap (μ := (volume : Measure (ℝ × ℝ))) (ν := (volume : Measure ℝ)) D (Set.Ioc a b) f).symm

private theorem square_hinge {t : ℝ} (ht : 0 < t) (ht1 : t < 1) :
    (∫ y in unitOpenSquare, max (coordSum y-t) 0) = 1-t+t^3/6 := by
  let Q := unitOpenSquare
  let T := swOpenTriangle t
  have hTm : MeasurableSet T := (square_open.inter (isOpen_lt sum_cont continuous_const)).measurableSet
  have hsub : T ⊆ Q := fun _ hy => hy.1
  have hq : volume Q = 1 := (ch6Local% squareVolume)
  let : IsFiniteMeasure (volume.restrict Q) := ⟨by simp [hq]⟩
  have hc : IntegrableOn coordSum Q volume :=
    sum_cont.continuousOn.integrableOn_compact square_compact |>.mono_set square_subset
  have hlin : (∫ y in Q, coordSum y) = 1 := by
    unfold Q unitOpenSquare
    rw [Measure.volume_eq_prod, setIntegral_prod _ hc]
    have hvol : (volume : Measure ℝ).real (Set.Ioo 0 1) = 1 := by simp [Measure.real, Real.volume_Ioo]
    have hi : IntegrableOn (fun x : ℝ => x) (Set.Ioo 0 1) :=
      continuous_id.integrableOn_Icc.mono_set Set.Ioo_subset_Icc_self
    have hInt : (∫ x in Set.Ioo (0 : ℝ) 1, x) = 1/2 := by
      rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le (by norm_num),
        integral_id]
      norm_num
    have he (x : ℝ) : (∫ y in Set.Ioo (0:ℝ) 1, coordSum (x,y)) = x+1/2 := by
      change (∫ y in Set.Ioo (0:ℝ) 1, x+y) = _
      rw [integral_add (integrable_const _) hi, setIntegral_const, hvol, one_smul, hInt]
    simp_rw [he]
    rw [integral_add hi (integrable_const _), setIntegral_const, hvol, one_smul, hInt]
    norm_num
  let f := fun y => coordSum y-t
  have hf : IntegrableOn f Q volume :=
    (sum_cont.sub continuous_const).continuousOn.integrableOn_compact square_compact
      |>.mono_set square_subset
  have hsplit : (∫ y in Q, max (coordSum y-t) 0) =
      (∫ y in Q, f y) - ∫ y in T, f y := by
    rw [← setIntegral_sdiff hTm hf hsub]
    have hmax : IntegrableOn (fun y => max (coordSum y-t) 0) Q volume :=
      ((sum_cont.sub continuous_const).max continuous_const).continuousOn.integrableOn_compact
        square_compact |>.mono_set square_subset
    have hm := setIntegral_sdiff hTm hmax hsub
    have hz : (∫ y in T, max (coordSum y-t) 0) = 0 := by
      calc
        _ = ∫ y in T, (0 : ℝ) := by
          apply integral_congr_ae
          filter_upwards [ae_restrict_mem hTm] with y hy
          exact max_eq_right (sub_nonpos.mpr hy.2.le)
        _ = _ := integral_zero _ _
    rw [hz, sub_zero] at hm
    rw [← hm]
    apply integral_congr_ae
    filter_upwards [ae_restrict_mem (square_open.measurableSet.diff hTm)] with y hy
    exact max_eq_left (sub_nonneg.mpr (le_of_not_gt fun h => hy.2 ⟨hy.1,h⟩))
  rw [hsplit, integral_sub hc (integrable_const _), setIntegral_const, Measure.real, hq,
    ENNReal.toReal_one, one_smul, hlin]
  have h := triangle_sum_integral ht1 (f := fun r => r-t) (continuous_id.sub continuous_const)
  change (∫ y in T, f y) = _ at h
  rw [h, ← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le ht.le]
  have he (r : ℝ) : HasDerivAt (fun s => s^3/3-t*s^2/2) (r*(r-t)) r := by
    convert (((hasDerivAt_id r).pow 3).div_const (3:ℝ)).sub
      ((((hasDerivAt_id r).pow 2).const_mul t).div_const (2:ℝ)) using 1
    · rfl
    · norm_num; ring
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun r _ => he r)
    ((continuous_id.mul (continuous_id.sub continuous_const)).intervalIntegrable _ _)]
  ring

private theorem interior_gradient (M : Ch2OriginalModel) :
    let S := sSup (paidSWChordSums M.v)
    let A := kappa S
    ∀ {a}, A ≤ a → ∀ {y}, y ∈ unitOpenSquare → exclCutoff a < coordSum y →
      coordSum y ≠ S → DifferentiableAt ℝ (M.v A) y →
      grad2D (M.v a) y = (a+(universalCenteredAlloc M y).1, a+(universalCenteredAlloc M y).2) := by
  dsimp only
  let S := sSup (paidSWChordSums M.v)
  let A := kappa S
  obtain ⟨_,_,hA,_⟩ := onset_bounds M
  intro a ha y hy ht hs hd
  have h := (innerProfile_hasDerivAt_and_convex (hA.le.trans ha)).2.2.2.1 _ ht
  rcases lt_or_gt_of_ne hs with hyS | hyS
  · have hb : 0 ≤ a + F06FormalEconLab.Ch3.ch3BandSlope (coordSum y) := by
      rw [innerProfileDeriv, ite_eq_right ht.not_ge] at h
      unfold F06FormalEconLab.Ch3.ch3BandSlope
      linarith [h.1]
    have e : M.v a =ᶠ[nhds y] (fun z => innerProfile a (coordSum z)) := by
      filter_upwards [(square_open.inter (isOpen_lt sum_cont continuous_const)).mem_nhds
        (show y ∈ swOpenTriangle S from ⟨hy,hyS⟩)] with z hz
      rw [onset_continuation M a ha z (square_subset hz.1), continuationProfile, ite_eq_left hz.2.le]
    have hf := ((innerProfile_hasDerivAt_and_convex (hA.le.trans ha)).1 (coordSum y)).hasFDerivAt.comp y
      (show HasFDerivAt coordSum sumCLM y from sumCLM.hasFDerivAt)
    rw [grad2D, (hf.congr_of_eventuallyEq e).fderiv]
    simp [sumCLM, universalCenteredAlloc, hyS.le, innerProfileDeriv, ht.not_ge,
      F06FormalEconLab.Ch3.ch3BandSlope]
    ring
  · let L := fun z => (a-A)*(coordSum z-S) + innerProfile a S - innerProfile A S
    have he : M.v a =ᶠ[nhds y] fun z => M.v A z + L z := by
      filter_upwards [(square_open.inter (isOpen_lt continuous_const sum_cont)).mem_nhds
        (show y ∈ swOpenExterior S from ⟨hy,hyS⟩)] with z hz
      rw [onset_continuation M a ha z (square_subset hz.1), continuationProfile, ite_eq_right hz.2.not_ge]
      dsimp [L]; ring
    have hL : HasFDerivAt L ((a-A) • sumCLM) y :=
      (((show HasFDerivAt coordSum sumCLM y from sumCLM.hasFDerivAt).sub_const S).const_mul
        (a-A)).add_const _ |>.sub_const _
    rw [grad2D, ((hd.hasFDerivAt.add hL).congr_of_eventuallyEq he).fderiv]
    simp [sumCLM, universalCenteredAlloc, hyS.not_ge, grad2D]
    constructor <;> ring

private theorem excluded_gradient (M : Ch2OriginalModel) {a : ℝ}
    (ha : kappa (sSup (paidSWChordSums M.v)) ≤ a)
    {y : ℝ × ℝ} (hy : y ∈ swOpenTriangle (exclCutoff a)) :
    grad2D (M.v a) y = (0,0) := by
  have he : M.v a =ᶠ[nhds y] (fun _ => (0 : ℝ)) := by
    filter_upwards [(square_open.inter (isOpen_lt sum_cont continuous_const)).mem_nhds hy] with z hz
    have h := (ch6_onset_iff_triangular_zeroSet_and_marginal_profit_excess M).2.1 a ha |>.1
    exact (show z ∈ unitZeroSet (M.v a) from h ▸ ⟨square_subset hz.1,hz.2.le⟩).2
  rw [grad2D, he.fderiv_eq]
  simp

private theorem square_gradient_moment (M : Ch2OriginalModel) :
    let S := sSup (paidSWChordSums M.v)
    let A := kappa S
    ∀ a, A ≤ a →
      (∫ y in unitOpenSquare, ((grad2D (M.v a) y).1+(grad2D (M.v a) y).2)) -
        (∫ y in unitOpenSquare, ((grad2D (M.v A) y).1+(grad2D (M.v A) y).2)) =
      (2*a+a*(exclCutoff a)^2+(exclCutoff a)^3)-(2*A+A*S^2+S^3) := by
  dsimp only
  let Q := unitOpenSquare
  let S := sSup (paidSWChordSums M.v)
  let A := kappa S
  obtain ⟨hS,hS1,hA,hcut⟩ := onset_bounds M
  change exclCutoff A = S at hcut
  intro a ha
  change A ≤ a at ha
  let t := exclCutoff a
  let G := fun c y => (grad2D (M.v c) y).1+(grad2D (M.v c) y).2
  let T := swOpenTriangle S
  let U := swOpenTriangle t
  let g := fun y => 2*(a-kappa (coordSum y))
  have ha0 := hA.trans_le ha
  have ht := (exclCutoff_spec_and_kappa_inv ha0.le).1
  have htS : t ≤ S := hcut ▸ cutoff_anti.antitoneOn hA.le ha0.le ha
  have ht1 := htS.trans_lt hS1
  have hg c (hc : 0 < c) : IntegrableOn (G c) Q :=
    ((ch6Local% gradientComponents) M hc).1.add ((ch6Local% gradientComponents) M hc).2
  have htm (v : ℝ) : MeasurableSet (swOpenTriangle v) :=
    (square_open.inter (isOpen_lt sum_cont continuous_const)).measurableSet
  have hsub (v : ℝ) : swOpenTriangle v ⊆ Q := fun _ hy => hy.1
  have hq : volume Q = 1 := (ch6Local% squareVolume)
  have hD : IntegrableOn (fun y => G a y - G A y) Q := (hg a ha0).sub (hg A hA)
  have hpoly (c v : ℝ) (hv : 0 < v) (hv1 : v < 1) :
      (∫ y in swOpenTriangle v, 2*(c-kappa (coordSum y))) =
        c*v^2 + v^3/2-v := by
    let F : ℝ → ℝ := fun s => 2*c*s+3/2*s^2-1
    have hmap : (∫ y in swOpenTriangle v, 2*(c-kappa (coordSum y))) =
        ∫ s in Set.Ioo 0 v, F s := by
      rw [← integral_map sum_cont.measurable.aemeasurable
        (by unfold kappa; fun_prop : AEStronglyMeasurable (fun s => 2*(c-kappa s)) _)]
      have hμ : (volume : Measure (ℝ × ℝ)).restrict (swOpenTriangle v) =
          (volume.restrict Q).restrict (coordSum ⁻¹' Set.Iio v) := by
        rw [Measure.restrict_restrict (measurableSet_Iio.preimage sum_cont.measurable)]
        congr 1; ext; exact and_comm
      rw [hμ, ← Measure.restrict_map sum_cont.measurable measurableSet_Iio, (ch6Local% squareSumMap),
        restrict_withDensity measurableSet_Iio,
        integral_withDensity_eq_integral_toReal_smul
          (ch6Local% sumSliceContinuous).measurable.ennreal_ofReal
          (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top),
        ← integral_indicator measurableSet_Iio, ← integral_indicator measurableSet_Ioo]
      apply integral_congr_ae
      refine Eventually.of_forall fun s => ?_
      by_cases hs : s < v
      · rw [Set.indicator_of_mem (show s ∈ Set.Iio v from hs)]
        have h1 := hs.trans hv1
        have he : (ch6Local% sumSlice) s = s :=
          show min 1 s - max 0 (s-1) = s by rw [min_eq_right h1.le, max_eq_left (by linarith), sub_zero]
        rw [he]
        by_cases hp : 0 < s
        · rw [Set.indicator_of_mem (show s ∈ Set.Ioo 0 v from ⟨hp,hs⟩), ENNReal.toReal_ofReal hp.le,
            smul_eq_mul]
          unfold kappa F
          field_simp
          ring
        · rw [Set.indicator_of_notMem (fun h : s ∈ Set.Ioo 0 v => hp h.1),
            ENNReal.ofReal_eq_zero.mpr (le_of_not_gt hp), ENNReal.toReal_zero, zero_smul]
      · rw [Set.indicator_of_notMem (show s ∉ Set.Iio v from hs),
          Set.indicator_of_notMem (fun h : s ∈ Set.Ioo 0 v => hs h.2)]
    rw [hmap, ← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le hv.le]
    have hd (s : ℝ) : HasDerivAt (fun r => c*r^2+r^3/2-r) (F s) s := by
      convert ((((hasDerivAt_id s).pow 2).const_mul c).add
        (((hasDerivAt_id s).pow 3).div_const (2:ℝ))).sub (hasDerivAt_id s) using 1
      · rfl
      · dsimp [F]; ring
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun _ _ => hd _)
      ((by unfold F; fun_prop : Continuous F).intervalIntegrable _ _)]
    ring
  have hgi (v : ℝ) (hv1 : v < 1) : IntegrableOn g (swOpenTriangle v) volume := by
    -- The singular term is locally integrable because the slice length is s.
    have hmap : Measure.map coordSum (volume.restrict (swOpenTriangle v)) =
        ((volume : Measure ℝ).restrict (Set.Iio v)).withDensity
          (fun r => ENNReal.ofReal ((ch6Local% sumSlice) r)) := by
      rw [show (volume : Measure (ℝ × ℝ)).restrict (swOpenTriangle v) =
          (volume.restrict Q).restrict (coordSum ⁻¹' Set.Iio v) by
        rw [Measure.restrict_restrict (measurableSet_Iio.preimage sum_cont.measurable)]
        congr 1; ext; exact and_comm,
        ← Measure.restrict_map sum_cont.measurable measurableSet_Iio, (ch6Local% squareSumMap),
        restrict_withDensity measurableSet_Iio]
    have hmeas : Measurable (fun s : ℝ => 2*(a-kappa s)) := by unfold kappa; fun_prop
    have hv : Integrable (fun s : ℝ => 2*(a-kappa s)) (Measure.map coordSum (volume.restrict (swOpenTriangle v))) := by
      rw [hmap]
      apply (integrable_withDensity_iff_integrable_smul₀'
        (ch6Local% sumSliceContinuous).measurable.ennreal_ofReal.aemeasurable
        (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)).2
      have hc : Integrable (fun s : ℝ => 2*a*s+3/2*s^2-1)
          (volume.restrict (Set.Icc 0 2)) := (by fun_prop : Continuous _).integrableOn_Icc
      have hci := (integrable_indicator_iff (measurableSet_Icc : MeasurableSet (Set.Icc (0:ℝ) 2))).2 hc
      apply (hci.mono_measure Measure.restrict_le_self).congr
      have hn : ∀ᵐ s : ℝ ∂(volume : Measure ℝ), s ≠ 0 :=
        ae_iff.mpr (by simpa only [not_not, Set.ofPred_eq_eq_singleton] using (measure_singleton (μ := (volume : Measure ℝ)) (0:ℝ)))
      filter_upwards [ae_restrict_mem (μ := (volume : Measure ℝ)) measurableSet_Iio,
        ae_restrict_of_ae (s := Set.Iio v) hn] with s hs hne
      have h1 : s < 1 := (show s < v from hs).trans hv1
      have he : (ch6Local% sumSlice) s = s :=
        show min 1 s - max 0 (s-1) = s by rw [min_eq_right h1.le, max_eq_left (by linarith), sub_zero]
      rw [he]
      rcases lt_or_ge 0 s with hp | hp
      · rw [Set.indicator_of_mem (show s ∈ Set.Icc (0:ℝ) 2 from ⟨hp.le,by linarith⟩),
          ENNReal.toReal_ofReal hp.le, smul_eq_mul]
        unfold kappa
        field_simp
        ring
      · have hneg := lt_of_le_of_ne hp hne
        rw [Set.indicator_of_notMem (fun h : s ∈ Set.Icc (0:ℝ) 2 => hneg.not_ge h.1),
          ENNReal.ofReal_eq_zero.mpr hp, ENNReal.toReal_zero, zero_smul]
    exact (integrable_map_measure hmeas.aestronglyMeasurable sum_cont.measurable.aemeasurable).mp hv
  have hG := M.hRademacher _ (M.hConv A hA) (M.hCont A hA) (M.hLip A hA)
  have hsplit : (∫ y in Q, (G a y-G A y)) =
      (∫ y in Q, (2*(a-A) : ℝ)) + (∫ y in T, g y) -
        (∫ y in T, (2*(a-A) : ℝ)) - (∫ y in U, g y) := by
    have hconst : IntegrableOn (fun _ : ℝ × ℝ => 2*(a-A)) Q := by
      let : IsFiniteMeasure (volume.restrict Q) := ⟨by simp [hq]⟩
      exact integrable_const _
    have hT : T ⊆ Q := hsub S
    have hU : U ⊆ T := fun _ h => ⟨h.1,h.2.trans_le htS⟩
    have hE : (∫ y in Q \ T, (G a y-G A y)) = ∫ y in Q \ T, (2*(a-A) : ℝ) := by
      apply integral_congr_ae
      filter_upwards [ae_restrict_mem (square_open.measurableSet.diff (htm S)),
        ae_restrict_of_ae_restrict_of_subset Set.sdiff_subset hG,
        ae_restrict_of_ae_restrict_of_subset Set.sdiff_subset (square_ae_off S)] with y hy hd hn
      have hs : S < coordSum y := lt_of_le_of_ne (le_of_not_gt fun h => hy.2 ⟨hy.1,h⟩) hn.symm
      have hz := interior_gradient M ha hy.1 (htS.trans_lt hs) hn hd
      rw [show universalCenteredAlloc M y = ((grad2D (M.v A) y).1-A,(grad2D (M.v A) y).2-A) by
        unfold universalCenteredAlloc
        exact ite_eq_right hs.not_ge] at hz
      dsimp [G]
      rw [hz]
      dsimp only
      ring
    have hBand : (∫ y in T \ U, (G a y-G A y)) = ∫ y in T \ U, g y := by
      apply integral_congr_ae
      have hsub' : T \ U ⊆ Q := Set.sdiff_subset.trans hT
      filter_upwards [ae_restrict_mem ((htm S).diff (htm t)),
        ae_restrict_of_ae_restrict_of_subset hsub' hG,
        ae_restrict_of_ae_restrict_of_subset hsub' (square_ae_off t)] with y hy hd hn
      have ht' : t < coordSum y :=
        lt_of_le_of_ne (le_of_not_gt fun h => hy.2 ⟨hy.1.1,h⟩) hn.symm
      have hz := interior_gradient M ha hy.1.1 ht' hy.1.2.ne hd
      have hza := excluded_gradient M le_rfl (show y ∈ swOpenTriangle (exclCutoff A) from hcut.symm ▸ hy.1)
      rw [show universalCenteredAlloc M y =
          (F06FormalEconLab.Ch3.ch3BandSlope (coordSum y),F06FormalEconLab.Ch3.ch3BandSlope (coordSum y)) by
        unfold universalCenteredAlloc
        exact ite_eq_left hy.1.2.le] at hz
      dsimp [G,g]
      rw [hz,hza]
      unfold F06FormalEconLab.Ch3.ch3BandSlope kappa
      ring
    have hZero : (∫ y in U, (G a y-G A y)) = 0 := by
      rw [← integral_zero (μ := volume.restrict U) (G := ℝ)]
      apply integral_congr_ae
      filter_upwards [ae_restrict_mem (htm t)] with y hy
      dsimp [G]
      rw [excluded_gradient M ha hy,
        excluded_gradient M le_rfl (show y ∈ swOpenTriangle (exclCutoff A) from hcut.symm ▸ hU hy)]
      norm_num
    linarith only [setIntegral_sdiff (htm S) hD hT, setIntegral_sdiff (htm S) hconst hT,
      setIntegral_sdiff (htm t) (hD.mono_set hT) hU, setIntegral_sdiff (htm t) (hgi S hS1) hU,
      hE,hBand,hZero]
  have hvolT : volume T = ENNReal.ofReal (S^2/2) :=
    (volume_swChord_zero_and_triangle_area hS hS1).2.1
  rw [← integral_sub (hg a ha0) (hg A hA), hsplit, hpoly a S hS hS1, hpoly a t ht ht1,
    setIntegral_const, setIntegral_const]
  simp only [Measure.real, hq, hvolT, ENNReal.toReal_one,
    ENNReal.toReal_ofReal (by positivity : 0 ≤ S^2/2), smul_eq_mul]
  have htq := (exclCutoff_spec_and_kappa_inv ha0.le).2.2.1
  have hSq := (exclCutoff_spec_and_kappa_inv hA.le).2.2.1
  rw [hcut] at hSq
  change (3/2)*t^2+2*a*t=1 at htq
  nlinarith only [congrArg (t * ·) htq, congrArg (S * ·) hSq]

/-- 3. Ch. 7 §7.2: Supercritical utility increment `v_b - v_a = ∫_a^b (s - t_c)_+ dc`, exact consumer
surplus derivative `C'(a) = 1 - t_a + t_a^3 / 6` (zero new assumptions), exact `Π'(a) - Π'(a_*)`,
full `Π'(a)`, `D'(a)`, incumbent individual DWL invariance, and bridge to `Foundations`. -/
theorem ch7_supercritical_marginal_welfare_of_rochet_chone
    (M : Ch2OriginalModel) :
    let SStar := sSup (paidSWChordSums M.v)
    let aStar := kappa SStar
    (∀ a b : ℝ, aStar ≤ a → a ≤ b → ∀ y ∈ unitClosedSquare,
      M.v b y - M.v a y = ∫ c in a..b, max (coordSum y - exclCutoff c) 0) ∧
    (∀ a : ℝ, aStar ≤ a →
      HasDerivWithinAt (fun x => rcConsumerSurplus (M.v x))
        (1 - exclCutoff a + (exclCutoff a) ^ 3 / 6) (Set.Ici aStar) a) ∧
    (∀ a : ℝ, aStar < a →
      HasDerivAt (fun x => rcConsumerSurplus (M.v x))
        (1 - exclCutoff a + (exclCutoff a) ^ 3 / 6) a ∧
      deriv (fun x => rcProfit x (M.v x)) a -
        (∫ y in unitOpenSquare, ((grad2D (M.v aStar) y).1 + (grad2D (M.v aStar) y).2) ∂volume) =
        (2 * a + a * (exclCutoff a) ^ 2 + (exclCutoff a) ^ 3) -
        (2 * aStar + aStar * (exclCutoff aStar) ^ 2 + (exclCutoff aStar) ^ 3) ∧
      ∀ᵐ y ∂(volume.restrict {y ∈ unitOpenSquare | exclCutoff a < coordSum y}),
        sqDist2D (a + y.1, a + y.2) (grad2D (M.v a) y) =
          sqDist2D y (universalCenteredAlloc M y)) ∧
    (Ch6FirstMomentIdentity M aStar →
      (∀ a : ℝ, aStar ≤ a →
        HasDerivAt (fun x => rcProfit x (M.v x))
          (2 * a + a * (exclCutoff a) ^ 2 + (exclCutoff a) ^ 3) a ∧
        HasDerivWithinAt (fun x => rcDeadweightLoss x (M.v x))
          (a * (exclCutoff a) ^ 2 + (exclCutoff a) ^ 3 / 3) (Set.Ici aStar) a) ∧
      (∀ a : ℝ, aStar < a →
        HasDerivAt (fun x => rcDeadweightLoss x (M.v x))
          (a * (exclCutoff a) ^ 2 + (exclCutoff a) ^ 3 / 3) a)) := by
  dsimp only
  let S := sSup (paidSWChordSums M.v)
  let A := kappa S
  obtain ⟨_,hS1,hA,hcut⟩ := onset_bounds M
  change 0 < A at hA
  change exclCutoff A = S at hcut
  let g := fun a : ℝ => 1 - exclCutoff a + (exclCutoff a)^3/6
  have hg : Continuous g := by unfold g exclCutoff; fun_prop
  have hinc := utility_increment M
  have hCS (a : ℝ) (ha : A ≤ a) :
      rcConsumerSurplus (M.v a) = rcConsumerSurplus (M.v A) + (∫ c in A..a, g c) := by
    have hi (b : ℝ) (hb : 0 < b) : IntegrableOn (M.v b) unitOpenSquare volume :=
      ((M.hCont b hb).integrableOn_compact square_compact).mono_set square_subset
    suffices he : rcConsumerSurplus (M.v a) - rcConsumerSurplus (M.v A) =
        (∫ c in A..a, g c) by linarith
    unfold rcConsumerSurplus
    rw [← integral_sub (hi a (hA.trans_le ha)) (hi A hA)]
    have he : (∫ y in unitOpenSquare, (M.v a y - M.v A y)) =
        (∫ y in unitOpenSquare, (∫ c in A..a, max (coordSum y-exclCutoff c) 0)) := by
      apply integral_congr_ae
      filter_upwards [ae_restrict_mem square_open.measurableSet] with y hy
      exact hinc A a le_rfl ha y (square_subset hy)
    rw [he, integrate_parameter square_subset ha
      (f := fun z => max (coordSum z.1-exclCutoff z.2) 0) (by unfold coordSum exclCutoff; fun_prop)]
    apply intervalIntegral.integral_congr
    rw [Set.uIcc_of_le ha]
    intro c hc
    have ht := (exclCutoff_spec_and_kappa_inv (hA.le.trans hc.1)).1
    have hle : exclCutoff c ≤ S := hcut ▸ cutoff_anti.antitoneOn hA.le (hA.le.trans hc.1) hc.1
    exact square_hinge ht (hle.trans_lt hS1)
  have hCsD (a : ℝ) (ha : A ≤ a) :
      HasDerivWithinAt (fun x => rcConsumerSurplus (M.v x)) (g a) (Set.Ici A) a := by
    apply (((intervalIntegral.integral_hasDerivAt_right (hg.intervalIntegrable A a)
      hg.aestronglyMeasurable.stronglyMeasurableAtFilter hg.continuousAt).const_add
      (rcConsumerSurplus (M.v A))).hasDerivWithinAt).congr hCS (hCS a ha)
  have hCsFull (a : ℝ) (ha : A < a) :
      HasDerivAt (fun x => rcConsumerSurplus (M.v x)) (g a) a :=
    (hCsD a ha.le).hasDerivAt (Ici_mem_nhds ha)
  let G := fun a => ∫ y in unitOpenSquare, ((grad2D (M.v a) y).1 + (grad2D (M.v a) y).2)
  let P := fun a => 2*a+a*(exclCutoff a)^2+(exclCutoff a)^3
  have hG (a : ℝ) (ha : A ≤ a) : G a - G A = P a - P A := by
    simpa only [G,P,hcut] using square_gradient_moment M a ha
  have hD (a : ℝ) (ha : A ≤ a) :
      HasDerivAt (fun x => rcProfit x (M.v x)) (G a) a :=
    (ch6_l2_grad_lipschitz_and_profit_envelope_deriv M).2.2 (hA.trans_le ha)
  refine ⟨hinc, hCsD, ?_, ?_⟩
  · intro a ha
    refine ⟨hCsFull a ha, (hD a ha.le).deriv ▸ hG a ha.le, ?_⟩
    let U := {y ∈ unitOpenSquare | exclCutoff a < coordSum y}
    have hU : IsOpen U := square_open.inter (isOpen_lt continuous_const sum_cont)
    have hSub : U ⊆ unitOpenSquare := fun _ hy => hy.1
    filter_upwards [ae_restrict_mem hU.measurableSet,
      ae_restrict_of_ae_restrict_of_subset hSub (square_ae_off S),
      ae_restrict_of_ae_restrict_of_subset hSub
        (M.hRademacher _ (M.hConv A hA) (M.hCont A hA) (M.hLip A hA))] with y hy hs hd
    rw [interior_gradient M ha.le hy.1 hy.2 hs hd]
    unfold sqDist2D
    simp only
    ring
  · intro hm
    have hGA : G A = P A := by
      have hZ := ((ch6_onset_iff_triangular_zeroSet_and_marginal_profit_excess M).2.1 A le_rfl).1
      have h := ((ch6_triangle_mu_integrals_and_exact_marginal_profit_identity M hA).2.2.2.2 hm).1
      rw [hZ] at h
      exact h.trans (by rw [(ch6_triangle_mu_integrals_and_exact_marginal_profit_identity M hA).2.1]; ring)
    have hP (a : ℝ) (ha : A ≤ a) :
        HasDerivAt (fun x => rcProfit x (M.v x)) (P a) a := by
      have h : G a = P a := by linarith [hG a ha]
      rw [← h]; exact hD a ha
    have hDw (a : ℝ) (ha : A ≤ a) :
        HasDerivWithinAt (fun x => rcDeadweightLoss x (M.v x))
          (a*(exclCutoff a)^2+(exclCutoff a)^3/3) (Set.Ici A) a := by
      have hf : HasDerivAt firstBestSurplus (2*a+1) a := by
        unfold firstBestSurplus
        convert ((((hasDerivAt_id a).pow 2).add (hasDerivAt_id a)).add_const (1/3 : ℝ)) using 1
        · rfl
        · norm_num
      have h := ((hf.sub (hP a ha)).hasDerivWithinAt.sub (hCsD a ha))
      have hh : 2*a+1-P a-g a = a*(exclCutoff a)^2+(exclCutoff a)^3/3 := by
        unfold g P
        nlinarith only [congrArg (exclCutoff a * ·)
          (exclCutoff_spec_and_kappa_inv (hA.le.trans ha)).2.2.1]
      rw [hh] at h
      apply h.congr_of_mem _ ha
      intro x hx
      change rcDeadweightLoss x (M.v x) = firstBestSurplus x - rcProfit x (M.v x) - rcConsumerSurplus (M.v x)
      linarith [(ch7_welfare_decomposition_and_euler_profit_eq_cost M (hA.trans_le hx)).2.2.2.2]
    exact ⟨fun a ha => ⟨hP a ha, hDw a ha⟩,
      fun a ha => (hDw a ha.le).hasDerivAt (Ici_mem_nhds ha)⟩

private theorem primitive_derivatives {a : ℝ} (ha : 0 < a) :
    HasDerivAt ch7PiPrim (2*a+a*(exclCutoff a)^2+(exclCutoff a)^3) a ∧
    HasDerivAt ch7CSPrim (1-exclCutoff a+(exclCutoff a)^3/6) a ∧
    HasDerivAt ch7DWLPrim (a*(exclCutoff a)^2+(exclCutoff a)^3/3) a := by
  let t := exclCutoff a
  let d := -4*t^2/(2+3*t^2)
  have hd : HasDerivAt exclCutoff d a := cutoff_deriv ha.le
  have ht : 0 < t := (exclCutoff_spec_and_kappa_inv ha.le).1
  have hn : t ≠ 0 := ht.ne'
  have hk : kappa t = a := (exclCutoff_spec_and_kappa_inv ha.le).2.2.2
  have hlog := (Real.hasDerivAt_log hn).comp a hd
  have h2 := hd.pow 2
  have h4 := hd.pow 4
  refine ⟨?_, ?_, ?_⟩
  · unfold ch7PiPrim
    convert ((((h2.const_mul (4:ℝ)).inv (by change 4*t^2 ≠ 0; positivity)).sub
      (hlog.const_mul (1/4:ℝ))).add (h2.const_mul (5/16:ℝ))).sub
        (h4.const_mul (3/64:ℝ)) using 1
    · ext x; simp [one_div]
    · norm_num
      change 2*a+a*t^2+t^3 =
        -(4*(2*t*d))/(4*t^2)^2 - 1/4*(t⁻¹*d) + 5/16*(2*t*d) - 3/64*(4*t^3*d)
      rw [← hk]
      unfold kappa d
      field_simp
      ring
  · unfold ch7CSPrim
    convert ((((hasDerivAt_id a).add (hlog.const_mul (1/2:ℝ))).add
      (h2.const_mul (1/3:ℝ))).sub (h4.const_mul (1/32:ℝ))) using 1
    · rfl
    · norm_num
      change 1-t+t^3/6 = 1+1/2*(t⁻¹*d)+1/3*(2*t*d)-1/32*(4*t^3*d)
      unfold d
      field_simp
      ring
  · unfold ch7DWLPrim
    convert (((hlog.const_mul (-1/4:ℝ)).sub (h2.const_mul (1/12:ℝ))).add
      (h4.const_mul (5/64:ℝ))) using 1
    · rfl
    · norm_num
      change a*t^2+t^3/3 = -(1/4*(t⁻¹*d))-1/12*(2*t*d)+5/64*(4*t^3*d)
      rw [← hk]
      unfold kappa d
      field_simp
      ring

private theorem primitive_limits :
    Tendsto (fun a : ℝ => ch7PiPrim a - (a^2+1/4*Real.log a)) atTop
        (nhds (3/4-1/4*Real.log (1/2))) ∧
    Tendsto (fun a : ℝ => ch7CSPrim a - (a-1/2*Real.log a)) atTop
        (nhds (1/2*Real.log (1/2))) ∧
    Tendsto (fun a : ℝ => ch7DWLPrim a - 1/4*Real.log a) atTop
        (nhds (-(1/4*Real.log (1/2)))) := by
  have hlog : Tendsto (fun a => Real.log (a*exclCutoff a)) atTop (nhds (Real.log (1/2))) :=
    (Real.continuousAt_log (by norm_num)).tendsto.comp cutoff_product_limit
  have h₂ := cutoff_zero_limit.pow 2
  have h₄ := cutoff_zero_limit.pow 4
  have e : ∀ᶠ a : ℝ in atTop, Real.log (a*exclCutoff a) = Real.log a + Real.log (exclCutoff a) := by
    filter_upwards [eventually_ge_atTop (1:ℝ)] with a ha
    exact Real.log_mul (by linarith) (exclCutoff_spec_and_kappa_inv (by linarith : 0 ≤ a)).1.ne'
  refine ⟨?_, ?_, ?_⟩
  · have h := (((tendsto_const_nhds (x := (3/4:ℝ))).sub (hlog.const_mul (1/4:ℝ))).sub
        (h₂.const_mul (1/4:ℝ))).sub (h₄.const_mul (3/64:ℝ))
    norm_num at h
    apply h.congr'
    filter_upwards [e, eventually_ge_atTop (1:ℝ)] with a he ha
    let t := exclCutoff a
    have ht : 0 < t := (exclCutoff_spec_and_kappa_inv (by linarith : 0 ≤ a)).1
    have hk : kappa t = a := (exclCutoff_spec_and_kappa_inv (by linarith : 0 ≤ a)).2.2.2
    have hsq : 1/(4*t^2)-a^2 = 3/4-9/16*t^2 := by
      rw [← hk]
      unfold kappa
      have hn := ht.ne'
      field_simp
      ring
    simp only [he, ch7PiPrim]
    change 3/4-1/4*(Real.log a+Real.log t)-1/4*t^2-3/64*t^4 = _
    change _ = 1/(4*t^2)-1/4*Real.log t+5/16*t^2-3/64*t^4-(a^2+1/4*Real.log a)
    linarith only [hsq]
  · have h := ((hlog.const_mul (1/2:ℝ)).add (h₂.const_mul (1/3:ℝ))).sub (h₄.const_mul (1/32:ℝ))
    norm_num at h
    apply h.congr'
    filter_upwards [e] with a ha
    simp only [ha, ch7CSPrim]
    ring
  · have h := ((hlog.const_mul (-1/4:ℝ)).sub (h₂.const_mul (1/12:ℝ))).add (h₄.const_mul (5/64:ℝ))
    norm_num at h
    apply h.congr'
    filter_upwards [e] with a ha
    simp only [ha, ch7DWLPrim]
    ring

private theorem derivative_difference_constant {A a b : ℝ} (ha : A ≤ a) (hab : a ≤ b)
    {f g d : ℝ → ℝ}
    (hf : ∀ x, A ≤ x → HasDerivWithinAt f (d x) (Set.Ici A) x)
    (hg : ∀ x, A ≤ x → HasDerivAt g (d x) x) :
    f b - f a = g b - g a := by
  have hsub : Set.Icc a b ⊆ Set.Ici A := fun _ hy => ha.trans hy.1
  let G := fun x => g x + (f a-g a)
  have hG (x : ℝ) (hx : A ≤ x) : HasDerivAt G (d x) x :=
    (hg x hx).add_const _
  have he := eq_of_has_deriv_right_eq (a := a) (b := b)
    (fun x hx => (hf x (ha.trans hx.1)).mono (Set.Ici_subset_Ici.mpr (ha.trans hx.1)))
    (fun x hx => (hG x (ha.trans hx.1)).hasDerivWithinAt)
    (fun x hx => ((hf x (hsub hx)).mono hsub).continuousWithinAt)
    (fun x hx => (hG x (hsub hx)).continuousAt.continuousWithinAt)
    (show f a = G a by dsimp [G]; ring) b ⟨hab, le_rfl⟩
  dsimp [G] at he
  linarith

private theorem exclusion_quadratic {t : ℝ} (ht : 0 < t) (ht1 : t < 1) (a : ℝ) :
    (1/2 : ℝ) * (∫ y in swOpenTriangle t, sqDist2D (a+y.1,a+y.2) (0,0)) =
      a^2*t^2/2+a*t^3/3+t^4/12 := by
  let T := swOpenTriangle t
  let f := fun y : ℝ × ℝ => (a+y.1)^2
  have hT : MeasurableSet T := (square_open.inter (isOpen_lt sum_cont continuous_const)).measurableSet
  have hSub : T ⊆ unitClosedSquare := fun _ hy => square_subset hy.1
  have hf : IntegrableOn f T volume :=
    ((continuous_const.add continuous_fst).pow 2).continuousOn.integrableOn_compact square_compact
      |>.mono_set hSub
  have hh : IntegrableOn (fun y : ℝ × ℝ => (a+y.2)^2) T volume :=
    ((continuous_const.add continuous_snd).pow 2).continuousOn.integrableOn_compact square_compact
      |>.mono_set hSub
  have hsym : (∫ y in T, (a+y.2)^2) = ∫ y in T, f y := by
    rw [← integral_indicator hT, ← integral_indicator hT, Measure.volume_eq_prod]
    have he : T.indicator (fun y : ℝ × ℝ => (a+y.2)^2) =
        fun z => T.indicator f z.swap := by
      funext z
      have he : z.swap ∈ T ↔ z ∈ T := by
        change ((z.2 ∈ Set.Ioo 0 1 ∧ z.1 ∈ Set.Ioo 0 1) ∧ z.2+z.1<t) ↔
          ((z.1 ∈ Set.Ioo 0 1 ∧ z.2 ∈ Set.Ioo 0 1) ∧ z.1+z.2<t)
        rw [add_comm z.2 z.1, @and_comm (z.2 ∈ Set.Ioo (0:ℝ) 1) (z.1 ∈ Set.Ioo (0:ℝ) 1)]
      by_cases hz : z ∈ T <;> simp [hz,he,f]
    rw [he, integral_prod_swap]
  have he : (∫ y in T, f y) = ∫ x in Set.Ioo 0 t, (t-x)*(a+x)^2 := by
    rw [← integral_indicator hT, Measure.volume_eq_prod, integral_prod _]
    · rw [← integral_indicator measurableSet_Ioo]
      apply integral_congr_ae
      refine Eventually.of_forall fun x => ?_
      have hs : Prod.mk x ⁻¹' T = (if x ∈ Set.Ioo 0 t then Set.Ioo 0 (t-x) else ∅) := by
        by_cases hx : x ∈ Set.Ioo 0 t
        · rw [ite_eq_left hx]
          ext y
          change ((x ∈ Set.Ioo 0 1 ∧ y ∈ Set.Ioo 0 1) ∧ x+y<t) ↔ (0<y ∧ y<t-x)
          constructor
          · exact fun h => ⟨h.1.2.1, by linarith [h.2]⟩
          · exact fun h => ⟨⟨⟨hx.1,hx.2.trans ht1⟩,⟨h.1,by linarith [hx.1,h.2]⟩⟩,by linarith [h.2]⟩
        · rw [ite_eq_right hx]
          apply Set.eq_empty_iff_forall_notMem.mpr
          intro y hy
          have he : x+y<t := hy.2
          have hp : 0<y := hy.1.2.1
          exact hx ⟨hy.1.1.1, by linarith⟩
      have hI : (fun y : ℝ => T.indicator f (x,y)) =
          (Prod.mk x ⁻¹' T).indicator (fun _ => (a+x)^2) := rfl
      dsimp only
      rw [hI, hs]
      by_cases hx : x ∈ Set.Ioo 0 t
      · rw [ite_eq_left hx, Set.indicator_of_mem hx, integral_indicator measurableSet_Ioo,
          setIntegral_const, Measure.real, Real.volume_Ioo, sub_zero,
          ENNReal.toReal_ofReal (sub_nonneg.mpr hx.2.le), smul_eq_mul]
      · rw [ite_eq_right hx, Set.indicator_of_notMem hx]
        simp
    · rw [← Measure.volume_eq_prod]
      exact (integrable_indicator_iff hT).2 hf
  simp only [sqDist2D, sub_zero]
  rw [integral_add hf hh, hsym, he, ← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le ht.le]
  let F := fun x => t*a^2*x + (2*t*a-a^2)*x^2/2 + (t-2*a)*x^3/3-x^4/4
  have hd (x : ℝ) : HasDerivAt F ((t-x)*(a+x)^2) x := by
    let h := hasDerivAt_id x
    convert ((((h.const_mul (t*a^2)).add (((h.pow 2).const_mul (2*t*a-a^2)).div_const (2:ℝ))).add
      (((h.pow 3).const_mul (t-2*a)).div_const (3:ℝ))).sub ((h.pow 4).div_const (4:ℝ))) using 1
    · rfl
    · norm_num; ring
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ => hd x)
    ((by fun_prop : Continuous (fun x => (t-x)*(a+x)^2)).intervalIntegrable _ _)]
  unfold F
  ring

/-- 4. Ch. 7 §7.2 primitives and `a → ∞` asymptotics: exact closed-form primitives `ch7PiPrim`, `ch7CSPrim`,
`ch7DWLPrim`, exact finite differences on `M.v`, `Π = a^2 + (1/4) log a + O(1)`, `C = a - (1/2) log a + O(1)`,
`D = (1/4) log a + O(1)`, exclusion-only DWL `→ 1/8`, and `D(a) / firstBestSurplus a → 0`. -/
theorem ch7_supercritical_primitives_and_asymptotics
    (M : Ch2OriginalModel) :
    let SStar := sSup (paidSWChordSums M.v)
    let aStar := kappa SStar
    (∀ a : ℝ, 0 < a →
      HasDerivAt ch7PiPrim (2 * a + a * (exclCutoff a) ^ 2 + (exclCutoff a) ^ 3) a ∧
      HasDerivAt ch7CSPrim (1 - exclCutoff a + (exclCutoff a) ^ 3 / 6) a ∧
      HasDerivAt ch7DWLPrim (a * (exclCutoff a) ^ 2 + (exclCutoff a) ^ 3 / 3) a) ∧
    (∀ a b : ℝ, aStar ≤ a → a ≤ b →
      rcConsumerSurplus (M.v b) - rcConsumerSurplus (M.v a) = ch7CSPrim b - ch7CSPrim a) ∧
    (Ch6FirstMomentIdentity M aStar → ∀ a b : ℝ, aStar ≤ a → a ≤ b →
      rcProfit b (M.v b) - rcProfit a (M.v a) = ch7PiPrim b - ch7PiPrim a ∧
      rcDeadweightLoss b (M.v b) - rcDeadweightLoss a (M.v a) = ch7DWLPrim b - ch7DWLPrim a) ∧
    (∃ kPi kCS kDWL : ℝ,
      Filter.Tendsto (fun a : ℝ => ch7PiPrim a - (a ^ 2 + (1 / 4) * Real.log a)) Filter.atTop (nhds kPi) ∧
      Filter.Tendsto (fun a : ℝ => ch7CSPrim a - (a - (1 / 2) * Real.log a)) Filter.atTop (nhds kCS) ∧
      Filter.Tendsto (fun a : ℝ => ch7DWLPrim a - (1 / 4) * Real.log a) Filter.atTop (nhds kDWL)) ∧
    (∀ a : ℝ, aStar ≤ a →
      (1 / 2) * ∫ y in swOpenTriangle (exclCutoff a),
        sqDist2D (a + y.1, a + y.2) (grad2D (M.v a) y) ∂volume =
        a ^ 2 * (exclCutoff a) ^ 2 / 2 + a * (exclCutoff a) ^ 3 / 3 + (exclCutoff a) ^ 4 / 12) ∧
    Filter.Tendsto
      (fun a : ℝ =>
        a ^ 2 * (exclCutoff a) ^ 2 / 2 + a * (exclCutoff a) ^ 3 / 3 + (exclCutoff a) ^ 4 / 12)
      Filter.atTop (nhds (1 / 8)) ∧
    (Ch6FirstMomentIdentity M aStar →
      Filter.Tendsto (fun a : ℝ => rcDeadweightLoss a (M.v a) / firstBestSurplus a)
        Filter.atTop (nhds 0)) := by
  dsimp only
  let S := sSup (paidSWChordSums M.v)
  let A := kappa S
  obtain ⟨_, hS1, hA, hcut⟩ := onset_bounds M
  change 0 < A at hA
  change exclCutoff A = S at hcut
  have hw := ch7_supercritical_marginal_welfare_of_rochet_chone M
  dsimp only at hw
  have hDif (hm : Ch6FirstMomentIdentity M A) (a b : ℝ) (ha : A ≤ a) (hab : a ≤ b) :
      rcProfit b (M.v b) - rcProfit a (M.v a) = ch7PiPrim b - ch7PiPrim a ∧
      rcDeadweightLoss b (M.v b) - rcDeadweightLoss a (M.v a) = ch7DWLPrim b - ch7DWLPrim a := by
    have hd := (hw.2.2.2 hm).1
    exact ⟨derivative_difference_constant ha hab
      (fun x hx => (hd x hx).1.hasDerivWithinAt)
      (fun x hx => (primitive_derivatives (hA.trans_le hx)).1),
      derivative_difference_constant ha hab (fun x hx => (hd x hx).2)
        (fun x hx => (primitive_derivatives (hA.trans_le hx)).2.2)⟩
  obtain ⟨hPi,hCS,hD⟩ := primitive_limits
  refine ⟨fun _ => primitive_derivatives, ?_, hDif, ⟨_,_,_,hPi,hCS,hD⟩, ?_, ?_, ?_⟩
  · intro a b ha hab
    exact derivative_difference_constant ha hab hw.2.1
      (fun x hx => (primitive_derivatives (hA.trans_le hx)).2.1)
  · intro a ha
    have ht := (exclCutoff_spec_and_kappa_inv (hA.le.trans ha)).1
    have htS : exclCutoff a ≤ S := hcut ▸ cutoff_anti.antitoneOn hA.le (hA.le.trans ha) ha
    have ht1 := htS.trans_lt hS1
    have he : (∫ y in swOpenTriangle (exclCutoff a),
        sqDist2D (a+y.1,a+y.2) (grad2D (M.v a) y)) =
        ∫ y in swOpenTriangle (exclCutoff a), sqDist2D (a+y.1,a+y.2) (0,0) := by
      apply integral_congr_ae
      filter_upwards [ae_restrict_mem ((square_open.inter (isOpen_lt sum_cont continuous_const)).measurableSet)] with y hy
      rw [excluded_gradient M ha hy]
    rw [he]
    exact exclusion_quadratic ht ht1 a
  · have h := (((cutoff_product_limit.pow 2).div_const (2:ℝ)).add
        ((cutoff_product_limit.mul (cutoff_zero_limit.pow 2)).div_const (3:ℝ))).add
      ((cutoff_zero_limit.pow 4).div_const (12:ℝ))
    norm_num at h
    apply h.congr
    intro a
    ring
  · intro hm
    let D := fun x => rcDeadweightLoss x (M.v x)
    let C := D A - ch7DWLPrim A
    have hv : ∀ᶠ a in atTop, D a = ch7DWLPrim a + C := by
      filter_upwards [eventually_ge_atTop A] with a ha
      dsimp [C,D]
      linarith only [(hDif hm A a le_rfl ha).2]
    have hi : Tendsto (fun a : ℝ => a⁻¹) atTop (nhds 0) := tendsto_inv_atTop_zero
    have hlog := Real.isLittleO_log_id_atTop.tendsto_div_nhds_zero
    have hn := ((hD.add (tendsto_const_nhds (x := C))).mul (hi.pow 2)).add
      ((hlog.mul hi).const_mul (1/4:ℝ))
    have hden := ((tendsto_const_nhds (x := (1:ℝ))).add hi).add ((hi.pow 2).const_mul (1/3:ℝ))
    norm_num at hn hden
    have h := hn.div hden (by norm_num)
    rw [zero_div] at h
    apply h.congr'
    filter_upwards [hv, eventually_ge_atTop (1:ℝ)] with a ha ha1
    change D a = _ at ha
    change _ = D a / firstBestSurplus a
    rw [ha]
    unfold firstBestSurplus
    have ha0 : a ≠ 0 := by linarith
    have hf : a^2+a+1/3 ≠ 0 := by positivity
    dsimp only [Pi.div_apply]
    field_simp
    ring

open Lean in
local elab "ch2Local%" m:ident n:ident : term =>
  return mkConst (mkPrivateNameCore
    (`F06FormalEconLab.Ch2 ++ m.getId) (`F06FormalEconLab.Ch2 ++ n.getId))

private theorem born_chord (M : Ch2OriginalModel) :
    let S := sSup (paidSWChordSums M.v)
    let A := kappa S
    ∀ δ > 0, grad2D (M.v (A+δ)) (S/2,S/2) = (δ,δ) ∧
      IsSupportingAffine (M.v (A+δ)) (innerProfile (A+δ) S-δ*S) (δ,δ) ∧
      affineContactSet (M.v (A+δ)) (innerProfile (A+δ) S-δ*S) (δ,δ) = swChord S := by
  dsimp only
  let S := sSup (paidSWChordSums M.v)
  let A := kappa S
  obtain ⟨hS,hS1,hA,hcut⟩ := onset_bounds M
  change 0 < S at hS
  change S < 1 at hS1
  change 0 < A at hA
  change exclCutoff A = S at hcut
  intro δ hδ
  let b := A+δ
  have hb : A < b := by dsimp [b]; linarith
  have hb0 := hA.trans hb
  have ht : exclCutoff b < S := hcut ▸ cutoff_anti hA.le hb0.le hb
  have hzS : innerProfile A S = 0 := ite_eq_left hcut.ge
  have hslope : innerProfileDeriv b S = δ := by
    rw [innerProfileDeriv, ite_eq_right ht.not_ge]
    change A+δ+3/4*S-1/(2*S)=δ
    unfold A kappa
    ring
  have hout (y : ℝ × ℝ) (hy : y ∈ unitClosedSquare) (hs : S < coordSum y) :
      0 < M.v A y := by
    have hz := (ch6_onset_iff_triangular_zeroSet_and_marginal_profit_excess M).2.1 A le_rfl |>.1
    refine lt_of_le_of_ne (M.hNonneg A hA y hy) ?_
    intro he
    have hm : y ∈ unitZeroSet (M.v A) := ⟨hy,he.symm⟩
    rw [hz,hcut] at hm
    exact hs.not_ge hm.2
  have hcomp (y : ℝ × ℝ) (hy : y ∈ unitClosedSquare) :
      let line := innerProfile b S - δ*S + δ*y.1 + δ*y.2
      line ≤ M.v b y ∧ (M.v b y = line ↔ coordSum y = S) := by
    dsimp only
    rw [onset_continuation M b hb.le y hy, continuationProfile]
    rcases lt_trichotomy (coordSum y) S with hs | hs | hs
    · rw [ite_eq_left hs.le]
      have hp := (ch2Local% ThresholdMain innerProfile_strict_tangent) hb0.le ht hs
      rw [← hslope] at *
      have ht' : innerProfile b S - innerProfileDeriv b S*S +
          innerProfileDeriv b S*y.1 + innerProfileDeriv b S*y.2 < innerProfile b (coordSum y) := by
        unfold coordSum at hp ⊢
        nlinarith only [hp]
      exact ⟨ht'.le, iff_of_false ht'.ne' hs.ne⟩
    · rw [ite_eq_left hs.le, hs]
      have he : innerProfile b S - δ*S + δ*y.1 + δ*y.2 = innerProfile b S := by
        unfold coordSum at hs
        nlinarith only [congrArg (δ * ·) hs]
      rw [he]
      simp
    · rw [ite_eq_right hs.not_ge, hzS]
      have hp := hout y hy hs
      have he : b-A = δ := by dsimp [b]; ring
      rw [he]
      have hlt : innerProfile b S - δ*S + δ*y.1 + δ*y.2 <
          M.v A y + δ*(coordSum y-S) + innerProfile b S - 0 := by
        unfold coordSum
        nlinarith only [hp]
      exact ⟨hlt.le, iff_of_false hlt.ne' hs.ne'⟩
  have hsp : IsSupportingAffine (M.v b) (innerProfile b S-δ*S) (δ,δ) :=
    fun y hy => (hcomp y hy).1
  have hc : affineContactSet (M.v b) (innerProfile b S-δ*S) (δ,δ) = swChord S := by
    ext y
    exact ⟨fun hy => ⟨hy.1,(hcomp y hy.1).2.mp hy.2⟩,
      fun hy => ⟨hy.1,(hcomp y hy.1).2.mpr hy.2⟩⟩
  have hi : S/2 ∈ Set.Ioo (0:ℝ) 1 := ⟨by linarith,by linarith⟩
  have he : (S/2,S/2) ∈ affineContactSet (M.v b) (innerProfile b S-δ*S) (δ,δ) := by
    rw [hc]
    exact ⟨square_subset ⟨hi,hi⟩, by unfold coordSum; ring⟩
  have hd := symmetric_diag_fderiv_and_supporting_slope (M.hConv b hb0) (M.hSymm b hb0)
    hi (M.hDiagDiff b hb0 _ hi)
  have hp := hd.2.2.2.2 _ _ hsp he
  refine ⟨?_,hsp,hc⟩
  unfold grad2D
  rw [hd.1]
  exact hp.symm

private theorem right_integral_power_limit {f : ℝ → ℝ} {L : ℝ} {n : ℕ} (hf : Continuous f)
    (h : Tendsto (fun u => f u/u^n) (nhdsWithin 0 (Set.Ioi 0)) (nhds L)) :
    Tendsto (fun d => (∫ u in (0:ℝ)..d, f u)/d^(n+1))
      (nhdsWithin 0 (Set.Ioi 0)) (nhds (L/(n+1))) := by
  rw [Metric.tendsto_nhds] at h ⊢
  intro ε hε
  obtain ⟨η,hη,hsub⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp (h (ε/2) (by positivity))
  have hI : Set.Ioo (0:ℝ) η ∈ nhdsWithin 0 (Set.Ioi 0) :=
    mem_nhdsGT_iff_exists_Ioo_subset.mpr ⟨η,hη,Set.Subset.rfl⟩
  filter_upwards [hI] with d hd
  have he (k : ℝ) :
      (∫ u in (0:ℝ)..d, k*u^n) = k*(d^(n+1)/(n+1)) := by
    rw [intervalIntegral.integral_const_mul, integral_pow]
    simp
  have hle (c : ℝ) (hc : c ∈ Set.Ioo 0 d) :
      (L-ε/2)*c^n ≤ f c ∧ f c ≤ (L+ε/2)*c^n := by
    have hbound := hsub ⟨hc.1,hc.2.trans hd.2⟩
    change dist (f c/c^n) L < ε/2 at hbound
    rw [Real.dist_eq, abs_lt] at hbound
    have hp : 0 < c^n := pow_pos hc.1 _
    exact ⟨(le_div_iff₀ hp).mp (by linarith [hbound.1]),
      (div_le_iff₀ hp).mp (by linarith [hbound.2])⟩
  have hi : IntervalIntegrable f volume 0 d := hf.intervalIntegrable 0 d
  have hlow := intervalIntegral.integral_mono_on_of_le_Ioo hd.1.le
    ((continuous_const.mul (continuous_id.pow n)).intervalIntegrable _ _) hi (fun c hc => (hle c hc).1)
  have hup := intervalIntegral.integral_mono_on_of_le_Ioo hd.1.le hi
    ((continuous_const.mul (continuous_id.pow n)).intervalIntegrable _ _) (fun c hc => (hle c hc).2)
  change (∫ u in (0:ℝ)..d, (L-ε/2)*u^n) ≤ _ at hlow
  change _ ≤ (∫ u in (0:ℝ)..d, (L+ε/2)*u^n) at hup
  rw [he] at hlow hup
  have hdpos : 0 < d^(n+1) := pow_pos hd.1 _
  have hl' : (L-ε/2)/(n+1:ℝ) ≤ (∫ u in (0:ℝ)..d, f u)/d^(n+1) := by
    apply (le_div_iff₀ hdpos).2
    convert hlow using 1; ring
  have hu' : (∫ u in (0:ℝ)..d, f u)/d^(n+1) ≤ (L+ε/2)/(n+1:ℝ) := by
    apply (div_le_iff₀ hdpos).2
    convert hup using 1; ring
  have hsmall : ε/2/(n+1:ℝ) < ε := by
    apply (div_lt_iff₀ (by positivity : 0 < (n:ℝ)+1)).2
    nlinarith [mul_nonneg hε.le (Nat.cast_nonneg n : 0 ≤ (n:ℝ))]
  rw [Real.dist_eq, abs_lt]
  rw [add_div] at hu'
  rw [sub_div] at hl'
  constructor <;> linarith

private theorem triangle_hinge {t S : ℝ} (ht : 0 < t) (htS : t ≤ S) (hS1 : S < 1) :
    (∫ y in swOpenTriangle S, max (coordSum y-t) 0) = (S-t)^2*(2*S+t)/6 := by
  have hc : Continuous (fun r : ℝ => max (r-t) 0) :=
    (continuous_id.sub continuous_const).max continuous_const
  rw [triangle_sum_integral hS1 hc, ← integral_Ioc_eq_integral_Ioo,
    ← intervalIntegral.integral_of_le (ht.le.trans htS)]
  have hi (a b : ℝ) : IntervalIntegrable (fun s => s*max (s-t) 0) volume a b :=
    (continuous_id.mul hc).intervalIntegrable a b
  have hsplit := intervalIntegral.integral_add_adjacent_intervals (hi 0 t) (hi t S)
  have hz : (∫ r in (0:ℝ)..t, r*max (r-t) 0) = 0 := by
    calc
      _ = (∫ r in (0:ℝ)..t, (0:ℝ)) := by
        apply intervalIntegral.integral_congr
        rw [Set.uIcc_of_le ht.le]
        intro r hr
        simp [max_eq_right (sub_nonpos.mpr hr.2)]
      _ = _ := by simp
  rw [← hsplit, hz, zero_add]
  have hpos : (∫ r in t..S, r*max (r-t) 0) = (∫ r in t..S, r*(r-t)) := by
    apply intervalIntegral.integral_congr
    rw [Set.uIcc_of_le htS]
    intro r hr
    simp [max_eq_left (sub_nonneg.mpr hr.1)]
  rw [hpos]
  have hd (r : ℝ) : HasDerivAt (fun s => s^3/3-t*s^2/2) (r*(r-t)) r := by
    convert (((hasDerivAt_id r).pow 3).div_const (3:ℝ)).sub
      ((((hasDerivAt_id r).pow 2).const_mul t).div_const (2:ℝ)) using 1
    · rfl
    · norm_num; ring
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun r _ => hd r)
    ((continuous_id.mul (continuous_id.sub continuous_const)).intervalIntegrable _ _)]
  ring

/-- 5. Ch. 7 §7.3 band birth three scaling powers at `a = a_* + δ` (`δ → 0+`):
population `S_* κ_S δ`, terminal quality `δ e` & utility `(κ_S / 2) δ^2`,
and integrated diagonal-band utility `(S_* κ_S^2 / 6) δ^3`. -/
theorem ch7_band_birth_three_scaling_powers
    (M : Ch2OriginalModel) :
    let SStar := sSup (paidSWChordSums M.v)
    let aStar := kappa SStar
    let K := ch7KappaS SStar
    0 < K ∧
    Filter.Tendsto (fun δ : ℝ => (SStar - exclCutoff (aStar + δ)) / δ)
      (nhdsWithin 0 (Set.Ioi 0)) (nhds K) ∧
    Filter.Tendsto (fun δ : ℝ => ((SStar ^ 2 - (exclCutoff (aStar + δ)) ^ 2) / 2) / δ)
      (nhdsWithin 0 (Set.Ioi 0)) (nhds (SStar * K)) ∧
    (∀ δ : ℝ, 0 < δ →
      grad2D (M.v (aStar + δ)) (SStar / 2, SStar / 2) = (δ, δ) ∧
      IsSupportingAffine (M.v (aStar + δ))
        (innerProfile (aStar + δ) SStar - δ * SStar) (δ, δ) ∧
      affineContactSet (M.v (aStar + δ))
        (innerProfile (aStar + δ) SStar - δ * SStar) (δ, δ) = swChord SStar) ∧
    Filter.Tendsto (fun δ : ℝ => M.v (aStar + δ) (SStar / 2, SStar / 2) / δ ^ 2)
      (nhdsWithin 0 (Set.Ioi 0)) (nhds (K / 2)) ∧
    Filter.Tendsto
      (fun δ : ℝ => (∫ y in swOpenTriangle SStar, M.v (aStar + δ) y ∂volume) / δ ^ 3)
      (nhdsWithin 0 (Set.Ioi 0)) (nhds (SStar * K ^ 2 / 6)) := by
  dsimp only
  let S := sSup (paidSWChordSums M.v)
  let A := kappa S
  let K := ch7KappaS S
  let t := fun d => exclCutoff (A+d)
  let F := fun d => S-t d
  let G := fun d => (F d)^2*(2*S+t d)/6
  let L := nhdsWithin (0:ℝ) (Set.Ioi 0)
  obtain ⟨hS,hS1,hA,hcut⟩ := onset_bounds M
  change 0 < S at hS
  change 0 < A at hA
  change exclCutoff A = S at hcut
  have harg : Continuous (fun d : ℝ => A + d) := continuous_const.add continuous_id
  have htwice : Continuous (fun d : ℝ => 2 * (A + d)) := harg.const_mul 2
  have hrad : Continuous (fun d : ℝ => 4 * (A + d)^2 + 6) :=
    ((harg.pow 2).const_mul 4).add continuous_const
  have htc : Continuous t :=
    ((Real.continuous_sqrt.comp hrad).sub htwice).div_const 3
  have hfc : Continuous F := continuous_const.sub htc
  have hsum : Continuous (fun d : ℝ => 2*S+t d) := continuous_const.add htc
  have hgc : Continuous G := ((hfc.pow 2).mul hsum).div_const 6
  have ht0 : t 0 = S := by simp [t,hcut]
  have hf0 : F 0 = 0 := by simp [F,ht0]
  have hK : 0 < K := by unfold K ch7KappaS; positivity
  have hF : HasDerivAt F K 0 := by
    have he : HasDerivAt (fun d : ℝ => A+d) 1 0 := (hasDerivAt_id (0:ℝ)).const_add A
    have hd := (cutoff_deriv (show 0 ≤ A+(0:ℝ) by simpa using hA.le)).comp (0:ℝ) he
    have he' : HasDerivAt F (-(-(4*S^2)/(2+3*S^2))) 0 := by
      simpa [F,t,hcut,Function.comp_def] using hd.const_sub S
    convert he' using 1
    unfold K ch7KappaS
    ring
  have hFL : Tendsto (fun d => F d/d) L (nhds K) := by
    apply hF.tendsto_slope_zero_right.congr
    intro d
    simp [hf0, div_eq_mul_inv, mul_comm]
  have htL : Tendsto t L (nhds S) := ht0 ▸ htc.continuousAt.continuousWithinAt
  have hlin := (hFL.mul ((htL.const_add S).div_const (2:ℝ)))
  have hGL : Tendsto (fun d => G d/d^2) L (nhds (S*K^2/2)) := by
    convert ((hFL.pow 2).mul ((htL.const_add (2*S)).div_const (6:ℝ))) using 1
    · ext d
      simp [G, div_eq_mul_inv]
      ring
    · congr 1; ring
  have hF1 : Tendsto (fun d : ℝ => F d / d^1) L (nhds K) := by
    simpa only [pow_one] using hFL
  have hFInt := right_integral_power_limit (n := 1) hfc hF1
  have hGInt := right_integral_power_limit (n := 2) hgc hGL
  have hv0 {y : ℝ × ℝ} (hy : y ∈ unitClosedSquare) (hs : coordSum y ≤ S) : M.v A y = 0 := by
    have hz := ((ch6_onset_iff_triangular_zeroSet_and_marginal_profit_excess M).2.1 A
      (show A ≤ kappa (sSup (paidSWChordSums M.v)) from le_rfl)).1
    have hyt : y ∈ swTriangle (exclCutoff A) := by
      rw [hcut]
      exact ⟨hy, hs⟩
    have hyz : y ∈ unitZeroSet (M.v A) := by
      rw [hz]
      exact hyt
    exact hyz.2
  have hpos : ∀ᶠ d in L, 0 < d :=
    (eventually_mem_nhdsWithin : ∀ᶠ d : ℝ in nhdsWithin 0 (Set.Ioi 0), d ∈ Set.Ioi 0)
  have hinc (d : ℝ) (hd : 0 ≤ d) (y : ℝ × ℝ) (hy : y ∈ unitClosedSquare) (hs : coordSum y ≤ S) :
      M.v (A+d) y = (∫ u in (0:ℝ)..d, max (coordSum y-t u) 0) := by
    have had : A ≤ A+d := le_add_of_nonneg_right hd
    have h := utility_increment M A (A+d)
      (show kappa (sSup (paidSWChordSums M.v)) ≤ A from le_rfl) had y hy
    rw [hv0 hy hs, sub_zero] at h
    have hshift := intervalIntegral.integral_comp_add_right
      (a := (0:ℝ)) (b := d) (f := fun u => max (coordSum y-exclCutoff u) 0) A
    rw [zero_add, add_comm d A] at hshift
    refine h.trans (hshift.symm.trans ?_)
    apply intervalIntegral.integral_congr
    intro u _
    change max (coordSum y-exclCutoff (u+A)) 0 = max (coordSum y-exclCutoff (A+u)) 0
    rw [add_comm u A]
  have htS {d : ℝ} (hd : 0 ≤ d) : t d ≤ S := by
    have he : A ≤ A+d := by linarith
    exact hcut ▸ cutoff_anti.antitoneOn hA.le (hA.le.trans he) he
  refine ⟨hK, hFL, ?_, born_chord M, ?_, ?_⟩
  · convert hlin using 1
    · ext d
      dsimp [F,t]
      ring
    · congr 1; ring
  · have hI : Tendsto (fun d => (∫ u in (0:ℝ)..d, F u)/d^2) L (nhds (K/2)) := by
      norm_num at hFInt ⊢
      exact hFInt
    apply hI.congr'
    filter_upwards [hpos] with d hd
    have hs : coordSum (S/2,S/2) = S := by unfold coordSum; ring
    have hi : S/2 ∈ Set.Icc (0:ℝ) 1 := ⟨by linarith,by linarith⟩
    rw [hinc d hd.le _ ⟨hi,hi⟩ hs.le, hs]
    congr 1
    apply intervalIntegral.integral_congr
    rw [Set.uIcc_of_le hd.le]
    intro u hu
    exact (max_eq_left (sub_nonneg.mpr (htS hu.1))).symm
  · have hI : Tendsto (fun d => (∫ u in (0:ℝ)..d, G u)/d^3) L (nhds (S*K^2/6)) := by
      convert hGInt using 1
      congr 1; ring
    apply hI.congr'
    filter_upwards [hpos] with d hd
    congr 1
    have htri : MeasurableSet (swOpenTriangle S) :=
      (square_open.inter (isOpen_lt sum_cont continuous_const)).measurableSet
    calc
      _ = (∫ u in (0:ℝ)..d, ∫ y in swOpenTriangle S, max (coordSum y-t u) 0) := by
        apply intervalIntegral.integral_congr
        rw [Set.uIcc_of_le hd.le]
        intro u hu
        exact (triangle_hinge (exclCutoff_spec_and_kappa_inv (show 0 ≤ A+u by linarith [hu.1])).1
          (htS hu.1) hS1).symm
      _ = _ := by
        rw [← integrate_parameter (D := swOpenTriangle S) (fun _ hx => square_subset hx.1) hd.le
          (f := fun z => max (coordSum z.1-t z.2) 0)
          (((sum_cont.comp continuous_fst).sub (htc.comp continuous_snd)).max continuous_const)]
        apply integral_congr_ae
        filter_upwards [ae_restrict_mem htri] with y hy
        exact (hinc d hd.le y (square_subset hy.1) hy.2.le).symm

private theorem local_quadratic_contact {v : ℝ × ℝ → ℝ} {U : Set (ℝ × ℝ)}
    (hcv : ConvexOn ℝ unitClosedSquare v) (hU : IsOpen U) (hsub : U ⊆ unitClosedSquare)
    {x : ℝ × ℝ} (hx : x ∈ U) (c p : ℝ)
    (hv : ∀ y ∈ U, v y = c+p*coordSum y+3/4*(coordSum y-coordSum x)^2) :
    IsSupportingAffine v c (p,p) ∧
    (∀ y ∈ affineContactSet v c (p,p), coordSum y = coordSum x) ∧
    (∀ y ∈ U, coordSum y = coordSum x → y ∈ affineContactSet v c (p,p)) := by
  let f := fun y => v y - (c+p*coordSum y)
  have hx0 : f x = 0 := by
    unfold f
    rw [hv x hx]
    ring
  have hcv' : ConvexOn ℝ unitClosedSquare f := by
    refine ⟨hcv.1, fun y hy z hz a b ha hb hab => ?_⟩
    have hi := hcv.2 hy hz ha hb hab
    have he : coordSum (a • y+b • z) = a*coordSum y+b*coordSum z := by
      dsimp [coordSum]; ring
    simp only [f, smul_eq_mul, he]
    change v (a • y+b • z) ≤ a*v y+b*v z at hi
    nlinarith only [hi, congrArg (c * ·) hab]
  have hmin : IsLocalMinOn f unitClosedSquare x := by
    apply Filter.Eventually.mono (nhdsWithin_le_nhds (hU.mem_nhds hx))
    intro y hy
    rw [hx0]
    dsimp [f]
    rw [hv y hy]
    nlinarith only [sq_nonneg (coordSum y-coordSum x)]
  have hm := IsMinOn.of_isLocalMinOn_of_convexOn (hsub hx) hmin hcv'
  have hs : IsSupportingAffine v c (p,p) := by
    intro y hy
    have he := hm hy
    rw [hx0] at he
    change 0 ≤ v y - (c+p*coordSum y) at he
    change c+p*y.1+p*y.2 ≤ v y
    unfold coordSum at he
    linarith only [he]
  refine ⟨hs, ?_, ?_⟩
  · intro y hy
    let z := fun t : ℝ => (1-t) • x+t • y
    have hzc : Continuous z :=
      ((continuous_const.sub continuous_id).smul continuous_const).add
        (continuous_id.smul continuous_const)
    have hz0 : z 0 = x := by simp [z]
    have hz : ∀ᶠ t : ℝ in nhdsWithin 0 (Set.Ioi 0), z t ∈ U :=
      nhdsWithin_le_nhds (hzc.continuousAt (hz0 ▸ hU.mem_nhds hx))
    have hpos : ∀ᶠ t : ℝ in nhdsWithin 0 (Set.Ioi 0), t ∈ Set.Ioo 0 1 :=
      mem_nhdsGT_iff_exists_Ioo_subset.mpr
        ⟨1, (show (1:ℝ) ∈ Set.Ioi 0 by
          change (0:ℝ) < 1
          exact zero_lt_one), Set.Subset.rfl⟩
    obtain ⟨t, htU, ht⟩ := (hz.and hpos).exists
    have hy0 : f y = 0 := by
      dsimp [f,coordSum]
      have he := hy.2
      change v y = c+p*y.1+p*y.2 at he
      rw [he]
      ring
    have hle := hcv'.2 (hsub hx) hy.1 (sub_nonneg.mpr ht.2.le) ht.1.le (show 1-t+t=1 by ring)
    rw [hx0,hy0,smul_zero,smul_zero,add_zero] at hle
    change f (z t) ≤ 0 at hle
    have hsum : coordSum (z t) - coordSum x = t*(coordSum y-coordSum x) := by
      dsimp [z,coordSum]; ring
    dsimp [f] at hle
    rw [hv _ htU, hsum] at hle
    have he : t * (coordSum y - coordSum x) = 0 := by nlinarith
    exact sub_eq_zero.mp ((mul_eq_zero.mp he).resolve_left ht.1.ne')
  · intro y hy he
    refine ⟨hsub hy,?_⟩
    change v y = c+p*y.1+p*y.2
    rw [hv y hy, sub_eq_zero.mpr he]
    unfold coordSum
    ring

private theorem seam_quadratic_impossible (M : Ch2OriginalModel) {a r : ℝ} {y₀ : ℝ × ℝ}
    (ha : kappa (sSup (paidSWChordSums M.v)) ≤ a)
    (hy₀ : y₀ ∈ swChord (sSup (paidSWChordSums M.v)))
    (hr : 0 < r) (hBall : Metric.ball y₀ r ⊆ unitOpenSquare)
    (hReach : MRZPaidLeafBoundaryReach (M.v a)) :
    ¬ ∀ y ∈ Metric.ball y₀ r, sSup (paidSWChordSums M.v) ≤ coordSum y →
        M.v a y = seamQuadratic a (sSup (paidSWChordSums M.v)) y := by
  intro hall
  let S := sSup (paidSWChordSums M.v)
  let A := kappa S
  obtain ⟨hS,hS1,hA,hcut⟩ := onset_bounds M
  change 0 < S at hS
  change S < 1 at hS1
  change 0 < A at hA
  change exclCutoff A = S at hcut
  have hs₀ : coordSum y₀ = S := hy₀.2
  let d := min (r/4) ((1-S)/4)
  have hd : 0 < d := lt_min (by positivity) (by linarith)
  have hd1 : d ≤ r/4 := min_le_left _ _
  have hd2 : d ≤ (1-S)/4 := min_le_right _ _
  let x := (y₀.1+d,y₀.2+d)
  let x' := (y₀.1+2*d,y₀.2)
  let u := S+2*d
  have hu0 : 0 < u := by dsimp [u]; linarith
  have hu1 : u < 1 := by dsimp [u]; linarith
  have huS : S < u := by dsimp [u]; linarith
  have hxu : coordSum x = u := by unfold x u coordSum; unfold coordSum at hs₀; linarith
  have hx'u : coordSum x' = u := by unfold x' u coordSum; unfold coordSum at hs₀; linarith
  let U := Metric.ball y₀ r ∩ {y | S < coordSum y}
  have hU : IsOpen U := Metric.isOpen_ball.inter (isOpen_lt continuous_const sum_cont)
  have hsub : U ⊆ unitClosedSquare := fun _ hy => square_subset (hBall hy.1)
  have hx : x ∈ U := by
    refine ⟨?_, show S < coordSum x from hxu ▸ huS⟩
    rw [Metric.mem_ball, Prod.dist_eq]
    simp [x, abs_of_pos hd]
    linarith
  have hx' : x' ∈ U := by
    refine ⟨?_, show S < coordSum x' from hx'u ▸ huS⟩
    rw [Metric.mem_ball, Prod.dist_eq]
    rw [show dist x'.1 y₀.1 = 2*d by
      rw [Real.dist_eq]
      change |y₀.1+2*d-y₀.1| = 2*d
      rw [show y₀.1+2*d-y₀.1 = 2*d by ring, abs_of_pos (by positivity)]]
    change max (2*d) (dist y₀.2 y₀.2) < r
    rw [dist_self, max_eq_left (by positivity)]
    linarith
  have ht : exclCutoff a ≤ S := hcut ▸ cutoff_anti.antitoneOn hA.le (hA.le.trans ha) ha
  have hslope : innerProfileDeriv a S = a-A :=
    (ch2Local% VariationalGrounding profile_slope_at_cut) (hA.le.trans ha) ht
  let p := (a-A)+3/2*(u-S)
  let q := 3/2*(u-S)
  let c := innerProfile a S + (a-A)*(u-S) + 3/4*(u-S)^2-p*u
  let cA := 3/4*(u-S)^2-q*u
  have hp : 0 < p := by dsimp [p]; linarith
  have hq : 0 < q := by dsimp [q]; linarith
  have hva (y : ℝ × ℝ) (hy : y ∈ U) :
      M.v a y = c+p*coordSum y+3/4*(coordSum y-coordSum x)^2 := by
    rw [hall y hy.1 hy.2.le, seamQuadratic, hslope,hxu]
    unfold c p
    ring
  have hvA (y : ℝ × ℝ) (hy : y ∈ U) :
      M.v A y = cA+q*coordSum y+3/4*(coordSum y-coordSum x)^2 := by
    have he := onset_continuation M a ha y (hsub hy)
    rw [continuationProfile, ite_eq_right hy.2.not_ge, show innerProfile A S = 0 from ite_eq_left hcut.ge] at he
    rw [hva y hy] at he
    rw [hxu] at he ⊢
    change _ = M.v A y + (a-A)*(coordSum y-S) + innerProfile a S - 0 at he
    dsimp only [c, p, cA, q] at he ⊢
    nlinarith only [he]
  obtain ⟨hsa,hlev,hin⟩ := local_quadratic_contact (M.hConv a (hA.trans_le ha)) hU hsub hx c p hva
  obtain ⟨hsA,hlevA,hinA⟩ := local_quadratic_contact (M.hConv A hA) hU hsub hx cA q hvA
  have hxContact := hin x hx rfl
  have hx'Contact := hin x' hx' (hx'u.trans hxu.symm)
  have hpaid (y : ℝ × ℝ) (hy : y ∈ affineContactSet (M.v a) c (p,p)) : 0 < M.v a y := by
    have hs := (hlev y hy).trans hxu
    have hz := (ch6_onset_iff_triangular_zeroSet_and_marginal_profit_excess M).2.1 a ha |>.1
    refine lt_of_le_of_ne (M.hNonneg a (hA.trans_le ha) y hy.1) ?_
    intro he
    have hh : y ∈ unitZeroSet (M.v a) := ⟨hy.1,he.symm⟩
    rw [hz] at hh
    exact (ht.trans_lt huS).not_ge (hs ▸ hh.2)
  obtain ⟨y,hyC,hyB⟩ := hReach c (p,p)
    (fun he => hp.ne' (congrArg Prod.fst he)) hsa hpaid
    ⟨x, ⟨hxContact,hBall hx.1⟩, x', ⟨hx'Contact,hBall hx'.1⟩,
      fun he => hd.ne' (by have h := congrArg Prod.fst he; dsimp [x,x'] at h; linarith)⟩
  have hyu := (hlev y hyC).trans hxu
  have hyA : y ∈ affineContactSet (M.v A) cA (q,q) := by
    have he := onset_continuation M a ha y hyC.1
    rw [continuationProfile, ite_eq_right (hyu.symm ▸ huS.not_ge),
      show innerProfile A S = 0 from ite_eq_left hcut.ge, hyu] at he
    have hya := hyC.2
    change M.v a y = c+p*y.1+p*y.2 at hya
    refine ⟨hyC.1,?_⟩
    change M.v A y = cA+q*y.1+q*y.2
    have hyu' : y.1+y.2=u := hyu
    change _ = M.v A y + (a-A)*(u-S) + innerProfile a S - 0 at he
    dsimp only [c, p, cA, q] at hya ⊢
    nlinarith only [he,hya,congrArg ((a-A)* ·) hyu']
  have hySwap : y.swap ∈ affineContactSet (M.v A) cA (q,q) := by
    refine ⟨⟨hyA.1.2,hyA.1.1⟩,?_⟩
    have he := hyA.2
    change M.v A (y.2,y.1) = cA+q*y.2+q*y.1
    rw [M.hSymm A hA _ hyA.1]
    change M.v A y = cA+q*y.1+q*y.2 at he
    linarith
  have hend : (0,u) ∈ affineContactSet (M.v A) cA (q,q) ∧
      (u,0) ∈ affineContactSet (M.v A) cA (q,q) := by
    have h1 : y.1 < 1 := by have he : y.1+y.2=u := hyu; linarith [hyA.1.2.1]
    have h2 : y.2 < 1 := by have he : y.1+y.2=u := hyu; linarith [hyA.1.1.1]
    have he : y.1 = 0 ∨ y.2 = 0 := by
      by_contra! h
      exact hyB.2 ⟨⟨lt_of_le_of_ne hyA.1.1.1 h.1.symm,h1⟩,
        ⟨lt_of_le_of_ne hyA.1.2.1 h.2.symm,h2⟩⟩
    rcases he with he | he
    · have h : y = (0,u) := Prod.ext he (by have h : y.1+y.2=u := hyu; linarith)
      rw [h] at hyA hySwap
      exact ⟨hyA,hySwap⟩
    · have h : y = (u,0) := Prod.ext (by have h : y.1+y.2=u := hyu; linarith) he
      rw [h] at hyA hySwap
      exact ⟨hySwap,hyA⟩
  have hface : affineContactSet (M.v A) cA (q,q) = swChord u := by
    ext z
    refine ⟨fun hz => ⟨hz.1,(hlevA z hz).trans hxu⟩, ?_⟩
    intro hz
    let t := z.1/u
    have ht : 0 ≤ t := div_nonneg hz.1.1.1 hu0.le
    have hzsum : z.1+z.2=u := hz.2
    have ht1 : t ≤ 1 := (div_le_one hu0).2 (by linarith [hz.1.2.1])
    have he : (1-t) • (0,u) + t • (u,0) = z := by
      have htu : t*u=z.1 := div_mul_cancel₀ _ hu0.ne'
      apply Prod.ext <;> dsimp <;> nlinarith only [htu,hzsum]
    have hlo := hsA z hz.1
    have hhi := (M.hConv A hA).2 hend.1.1 hend.2.1 (sub_nonneg.mpr ht1) ht
      (show 1-t+t=1 by ring)
    rw [he] at hhi
    have hL := hend.1.2
    have hR := hend.2.2
    change M.v A (0,u) = cA+q*0+q*u at hL
    change M.v A (u,0) = cA+q*u+q*0 at hR
    rw [hL,hR] at hhi
    change cA+q*z.1+q*z.2 ≤ M.v A z at hlo
    refine ⟨hz.1,?_⟩
    change M.v A z = cA+q*z.1+q*z.2
    simp only [smul_eq_mul] at hhi
    nlinarith only [hlo,hhi,congrArg (q* ·) hzsum]
  have hVal := hvA x hx
  rw [hxu, sub_self, zero_pow (by norm_num), mul_zero, add_zero] at hVal
  have hpos : 0 < cA+q*u := by
    unfold cA
    nlinarith only [sq_pos_of_pos (sub_pos.mpr huS)]
  have hChord : HasPaidSWChordAt (M.v A) u := ⟨⟨hu0,hu1⟩,cA,q,hq,hpos,hsA,hface⟩
  have hNo := (unique_critical_threshold_of_rochet_chone M).2.2.2.2.2.2.1 A ⟨hA,le_rfl⟩
  exact hNo (paidSWChordAt_implies_paidTwoEndedChord hChord)

private theorem halfplane_section {φ : ℝ × ℝ → ℝ} (hφ : ContDiff ℝ 1 φ)
    (hC : HasCompactSupport φ) (hQ : tsupport φ ⊆ unitOpenSquare) (S p : ℝ) :
    let E := {y : ℝ × ℝ | S < coordSum y}
    let m := fun y => p+3/2*(coordSum y-S)
    (∫ y in E, m y*(grad2D φ y).2) =
      -p*(∫ x : ℝ, φ (x,S-x)) - 3/2*(∫ y in E, φ y) := by
  dsimp only
  let E := {y : ℝ × ℝ | S < coordSum y}
  let m := fun y => p+3/2*(coordSum y-S)
  let f := fun y => m y*(grad2D φ y).2
  have hE := (isOpen_lt continuous_const sum_cont (f := fun _ => S)).measurableSet
  change MeasurableSet E at hE
  have hφ0 : ∀ y ∉ unitOpenSquare, φ y = 0 := fun y hy =>
    Function.notMem_support.mp (fun h => hy (hQ (subset_tsupport _ h)))
  have hd0 : ∀ y ∉ unitOpenSquare, (grad2D φ y).2 = 0 := by
    intro y hy
    have h : fderiv ℝ φ y = 0 :=
      Function.notMem_support.mp (fun h => hy (hQ (support_fderiv_subset ℝ h)))
    change fderiv ℝ φ y (0,1) = 0
    rw [h]
    rfl
  have hmCont : Continuous m :=
    continuous_const.add ((sum_cont.sub continuous_const).const_mul (3/2:ℝ))
  have hdCont : Continuous (fun y : ℝ × ℝ => fderiv ℝ φ y) :=
    hφ.continuous_fderiv one_ne_zero
  have hgCont : Continuous (fun y : ℝ × ℝ => fderiv ℝ φ y (0,1)) :=
    hdCont.clm_apply continuous_const
  have hf : Continuous f := hmCont.mul hgCont
  have hfC : HasCompactSupport f := (hC.fderiv_apply ℝ (0,1)).mul_left
  have hfi : Integrable (E.indicator f) volume :=
    (hf.integrable_of_hasCompactSupport hfC).indicator hE
  have hφi : Integrable (E.indicator φ) volume :=
    (hφ.continuous.integrable_of_hasCompactSupport hC).indicator hE
  rw [← integral_indicator hE, ← integral_indicator hE, Measure.volume_eq_prod,
    integral_prod _ hfi, integral_prod _ hφi]
  have hslice (g : ℝ × ℝ → ℝ) (x : ℝ) : (∫ y, E.indicator g (x,y)) =
      ∫ y in Set.Ioi (S-x), g (x,y) := by
    rw [← integral_indicator measurableSet_Ioi]
    apply integral_congr_ae
    refine Eventually.of_forall fun y => ?_
    have he : (x,y) ∈ E ↔ y ∈ Set.Ioi (S-x) := by
      change S < x+y ↔ S-x < y
      constructor <;> intro h <;> linarith
    by_cases hy : y ∈ Set.Ioi (S-x) <;> simp [he,hy]
  simp_rw [hslice]
  have hrow (x : ℝ) : (∫ y in Set.Ioi (S-x), f (x,y)) =
      -p*φ (x,S-x) - 3/2*(∫ y in Set.Ioi (S-x), φ (x,y)) := by
    let b := max 1 (S-x)+1
    have hb : S-x < b := by dsimp [b]; linarith [le_max_right (1:ℝ) (S-x)]
    have hb1 : 1 ≤ b := by dsimp [b]; linarith [le_max_left (1:ℝ) (S-x)]
    have hz {y : ℝ} (hy : b ≤ y) : (x,y) ∉ unitOpenSquare :=
      fun h => (hb1.trans hy).not_gt h.2.2
    have hcut (g : ℝ → ℝ) (hg : ∀ y ≥ b, g y = 0) :
        (∫ y in Set.Ioi (S-x), g y) = (∫ y in (S-x)..b, g y) := by
      rw [intervalIntegral.integral_of_le hb.le]
      exact setIntegral_eq_of_subset_of_forall_sdiff_eq_zero measurableSet_Ioi
        (fun _ hy => hy.1) (fun y hy => hg y (le_of_lt (lt_of_not_ge fun h => hy.2 ⟨hy.1,h⟩)))
    rw [hcut _ (fun y hy => by simp [f, hd0 _ (hz hy)]), hcut _ (fun y hy => hφ0 _ (hz hy))]
    have hD (y : ℝ) : HasDerivAt (fun r => φ (x,r)) (grad2D φ (x,y)).2 y := by
      have he : HasDerivAt (fun r : ℝ => (x,r)) (0,1) y := by
        simpa using (hasDerivAt_const y x).prodMk (hasDerivAt_id y)
      exact ((hφ.differentiable (by norm_num) (x,y)).hasFDerivAt.comp_hasDerivAt y he)
    have hM (y : ℝ) : HasDerivAt (fun r => m (x,r)) (3/2) y := by
      unfold m coordSum
      simpa using (((hasDerivAt_id y).const_add x).sub_const S).const_mul (3/2:ℝ) |>.const_add p
    have hDprod (y : ℝ) : HasDerivAt (fun r => m (x,r)*φ (x,r))
        ((3/2)*φ (x,y)+f (x,y)) y := (hM y).mul (hD y)
    have hfi' : IntervalIntegrable (fun y => f (x,y)) volume (S-x) b :=
      (hf.comp (continuous_const.prodMk continuous_id)).intervalIntegrable _ _
    have hφi' : IntervalIntegrable (fun y => φ (x,y)) volume (S-x) b :=
      (hφ.continuous.comp (continuous_const.prodMk continuous_id)).intervalIntegrable _ _
    have hFTC := intervalIntegral.integral_eq_sub_of_hasDerivAt
      (a := S-x) (b := b) (fun y _ => hDprod y) ((hφi'.const_mul _).add hfi')
    rw [intervalIntegral.integral_add (hφi'.const_mul (3/2:ℝ)) hfi',
      intervalIntegral.integral_const_mul, hφ0 _ (hz le_rfl), mul_zero] at hFTC
    have hm : m (x,S-x) = p := by unfold m coordSum; ring
    rw [hm] at hFTC
    linarith
  simp_rw [hrow]
  have him : Integrable (fun x => ∫ y in Set.Ioi (S-x), φ (x,y)) := by
    simp_rw [← hslice]
    exact hφi.integral_prod_left
  have hcLine : Continuous (fun x => φ (x,S-x)) :=
    hφ.continuous.comp (continuous_id.prodMk (continuous_const.sub continuous_id))
  have hiLine : Integrable (fun x => φ (x,S-x)) := by
    apply (integrable_indicator_iff measurableSet_Icc).2
      (hcLine.integrableOn_Icc (a := 0) (b := 1)) |>.congr
    refine Eventually.of_forall fun x => ?_
    by_cases hx : x ∈ Set.Icc (0:ℝ) 1
    · exact Set.indicator_of_mem hx _
    · rw [Set.indicator_of_notMem hx]
      exact (hφ0 (x,S-x) (fun h => hx (Set.Ioo_subset_Icc_self h.1))).symm
  rw [integral_sub (hiLine.const_mul (-p)) (him.const_mul (3/2:ℝ)),
    integral_const_mul, integral_const_mul]

private theorem seam_grad (a S : ℝ) (y : ℝ × ℝ) :
    HasFDerivAt (seamQuadratic a S)
      ((innerProfileDeriv a S+3/2*(coordSum y-S)) • sumCLM) y := by
  have hs : HasFDerivAt coordSum sumCLM y := sumCLM.hasFDerivAt
  have hd := (hasDerivAt_id (coordSum y)).sub_const S
  have h := ((hd.const_mul (innerProfileDeriv a S)).const_add (innerProfile a S)).add
    ((hd.pow 2).const_mul (3/4:ℝ))
  have hf := h.hasFDerivAt.comp y hs
  convert hf using 1
  · rfl
  · apply ContinuousLinearMap.ext
    intro z
    simp [sumCLM]
    ring

private theorem seam_poisson {φ : ℝ × ℝ → ℝ} (hφ : ContDiff ℝ 1 φ)
    (hC : HasCompactSupport φ) (hQ : tsupport φ ⊆ unitOpenSquare) (a S : ℝ) :
    (∫ y in {y : ℝ × ℝ | S < coordSum y},
      ((grad2D (seamQuadratic a S) y).1*(grad2D φ y).1+
       (grad2D (seamQuadratic a S) y).2*(grad2D φ y).2)) =
      -2*innerProfileDeriv a S*(∫ x : ℝ, φ (x,S-x)) -
        3*(∫ y in {y : ℝ × ℝ | S < coordSum y}, φ y) := by
  let p := innerProfileDeriv a S
  let E := {y : ℝ × ℝ | S < coordSum y}
  let m := fun y => p+3/2*(coordSum y-S)
  have hg (y : ℝ × ℝ) : grad2D (seamQuadratic a S) y = (m y,m y) := by
    rw [grad2D, (seam_grad a S y).fderiv]
    simp [sumCLM,m,p]
  simp_rw [hg]
  have hmCont : Continuous m :=
    continuous_const.add ((sum_cont.sub continuous_const).const_mul (3/2:ℝ))
  have hdCont : Continuous (fun y : ℝ × ℝ => fderiv ℝ φ y) :=
    hφ.continuous_fderiv one_ne_zero
  have hs (j : ℝ × ℝ) : IntegrableOn (fun y => m y * fderiv ℝ φ y j) E volume := by
    have hc : Continuous (fun y : ℝ × ℝ => m y * fderiv ℝ φ y j) :=
      hmCont.mul (hdCont.clm_apply continuous_const)
    exact (hc.integrable_of_hasCompactSupport ((hC.fderiv_apply ℝ j).mul_left)).integrableOn
  let τ := (ContinuousLinearEquiv.prodComm ℝ ℝ ℝ).toContinuousLinearMap
  let ψ := φ ∘ τ
  have hψ : ContDiff ℝ 1 ψ := hφ.comp τ.contDiff
  have hτ (y : ℝ × ℝ) : τ y = y.swap := rfl
  have hpc : HasCompactSupport ψ := by
    have he : HasCompactSupport (φ ∘ (Homeomorph.prodComm ℝ ℝ)) :=
      hC.comp_homeomorph _
    exact he
  have hsupp : tsupport ψ ⊆ unitOpenSquare := by
    have h : tsupport ψ ⊆ τ ⁻¹' tsupport φ := by
      apply closure_minimal _ (isClosed_closure.preimage τ.continuous)
      intro y hy
      exact subset_tsupport φ hy
    intro y hy
    have he := hQ (h hy)
    exact ⟨he.2,he.1⟩
  have hgrad (y : ℝ × ℝ) : (grad2D ψ y).2 = (grad2D φ y.swap).1 := by
    unfold grad2D ψ
    rw [(((hφ.differentiable (by norm_num) (τ y)).hasFDerivAt).comp y τ.hasFDerivAt).fderiv]
    rfl
  have hswap (f : ℝ × ℝ → ℝ) :
      (∫ y in E, f y.swap) = ∫ y in E, f y := by
    have hE : MeasurableSet E := (isOpen_lt (f := fun _ => S) continuous_const sum_cont).measurableSet
    rw [← integral_indicator hE, ← integral_indicator hE, Measure.volume_eq_prod]
    have he : E.indicator (fun y => f y.swap) = fun y => E.indicator f y.swap := by
      funext y
      have h : y.swap ∈ E ↔ y ∈ E := by change S < y.2+y.1 ↔ S < y.1+y.2; rw [add_comm y.2 y.1]
      by_cases hy : y ∈ E <;> simp [hy,h]
    rw [he, integral_prod_swap]
  have hline : (∫ x : ℝ, ψ (x,S-x)) = ∫ x : ℝ, φ (x,S-x) := by
    let e : ℝ ≃ᵐ ℝ := (MeasurableEquiv.neg ℝ).trans (MeasurableEquiv.addLeft S)
    have hp : MeasurePreserving e volume volume := (volume.measurePreserving_sub_left S)
    have hi := hp.integral_comp e.measurableEmbedding (fun x => φ (x,S-x))
    have he (x : ℝ) : e x = S-x := rfl
    have he' (x : ℝ) : S-(S-x) = x := by ring
    simpa only [ψ, Function.comp_apply, hτ, Prod.swap_prod_mk, he, he'] using hi
  have ho := halfplane_section hψ hpc hsupp S p
  dsimp only at ho
  simp_rw [hgrad] at ho
  have he : (∫ y in E, m y*(grad2D φ y.swap).1) = ∫ y in E, m y*(grad2D φ y).1 := by
    convert hswap (fun y => m y*(grad2D φ y).1) using 2
    simp [m,coordSum,add_comm]
  change (∫ y in E, m y*(grad2D φ y.swap).1) =
    -p*(∫ x : ℝ, ψ (x,S-x)) - 3/2*(∫ y in E, φ y.swap) at ho
  rw [he, hline, hswap] at ho
  have hi₁ : IntegrableOn (fun y => m y*(grad2D φ y).1) E volume := hs (1,0)
  have hi₂ : IntegrableOn (fun y => m y*(grad2D φ y).2) E volume := hs (0,1)
  change (∫ y in E, m y*(grad2D φ y).1 + m y*(grad2D φ y).2) = _
  rw [integral_add hi₁ hi₂, ho, halfplane_section hφ hC hQ S p]
  change _ = -2*p*(∫ x : ℝ, φ (x,S-x)) - 3*(∫ y in E, φ y)
  ring

/-- 6. Ch. 7 §7.4 positive-area one-ended bunching near the seam `s = S_*`: for `a ≥ a_*`, around every
`y₀ ∈ C_{S_*} ∩ Q` with `B_r(y₀) ⊆ Q` (`0 < r`), under `Ch7SeamPDEInterface M a y₀ r` (MRZ Thm 1.1
boundary-reaching leaves, singleton-leaf weak Poisson `Δv_a = 3` on zero-bunching exterior half-ball,
and generic 2D harmonic unique continuation), Lean derives weak harmonicity of `seamExtensionDiff`,
rules out `M.v a = seamQuadratic` on `B_r(y₀) ∩ {S_* ≤ s}` via reflection + MRZ Thm 1.1, and proves
`0 < volume (unitOneEndedBunchingRegion M a ∩ Metric.ball y₀ r ∩ swOpenExterior S_*)`. -/
theorem ch7_seam_one_ended_bunching_positive_area
    (M : Ch2OriginalModel) {a : ℝ} (ha : kappa (sSup (paidSWChordSums M.v)) ≤ a)
    {y₀ : ℝ × ℝ} (hy₀ : y₀ ∈ swChord (sSup (paidSWChordSums M.v)) ∩ unitOpenSquare)
    {r : ℝ} (hr : 0 < r) (hBall : Metric.ball y₀ r ⊆ unitOpenSquare)
    (H : Ch7SeamPDEInterface M a y₀ r) :
    let SStar := sSup (paidSWChordSums M.v)
    (¬ ∀ y ∈ Metric.ball y₀ r, SStar ≤ coordSum y →
        M.v a y = seamQuadratic a SStar y) ∧
    0 < volume (unitOneEndedBunchingRegion M a ∩ Metric.ball y₀ r ∩ swOpenExterior SStar) := by
  dsimp only
  let S := sSup (paidSWChordSums M.v)
  let B := Metric.ball y₀ r
  let q := seamQuadratic a S
  let w := seamExtensionDiff a S (M.v a)
  let P := {y : ℝ × ℝ | S < coordSum y}
  let E := B ∩ swOpenExterior S
  obtain ⟨_,_,hA,_⟩ := onset_bounds M
  have ha0 := hA.trans_le ha
  have hno := seam_quadratic_impossible M ha hy₀.1 hr hBall H.hBoundaryReach
  refine ⟨hno,?_⟩
  by_contra! hpos
  have hz : volume (unitOneEndedBunchingRegion M a ∩ B ∩ swOpenExterior S) = 0 :=
    nonpos_iff_eq_zero.mp hpos
  have hB : IsOpen B := Metric.isOpen_ball
  have hP : IsOpen P := isOpen_lt continuous_const sum_cont
  have hE : IsOpen E := hB.inter (square_open.inter hP)
  have hEP : E = B ∩ P := by
    ext y
    exact ⟨fun h => ⟨h.1,h.2.2⟩,fun h => ⟨h.1,hBall h.1,h.2⟩⟩
  have hEq : ∀ y ∈ unitClosedSquare, coordSum y = S → M.v a y = q y := by
    intro y hy hs
    rw [onset_continuation M a ha y hy, continuationProfile, ite_eq_left hs.le, hs]
    simp [q, seamQuadratic,hs]
  have hLipq : IsLipschitzOnSquare q := by
    let p := innerProfileDeriv a S
    let L := |p| + 3/4*(4+2*|S|)
    refine ⟨L,by dsimp [L]; positivity,fun x hx y hy => ?_⟩
    have hdiff : |coordSum x-coordSum y| ≤ |x.1-y.1|+|x.2-y.2| := by
      unfold coordSum
      rw [show x.1+x.2-(y.1+y.2) = (x.1-y.1)+(x.2-y.2) by ring]
      exact abs_add_le _ _
    have hsum : |coordSum x+coordSum y-2*S| ≤ 4+2*|S| := by
      have hx' : |coordSum x| ≤ 2 := by
        have h0 : 0 ≤ coordSum x := add_nonneg hx.1.1 hx.2.1
        rw [abs_of_nonneg h0]; unfold coordSum; linarith [hx.1.2,hx.2.2]
      have hy' : |coordSum y| ≤ 2 := by
        have h0 : 0 ≤ coordSum y := add_nonneg hy.1.1 hy.2.1
        rw [abs_of_nonneg h0]; unfold coordSum; linarith [hy.1.2,hy.2.2]
      calc
        _ ≤ |coordSum x+coordSum y|+|2*S| := abs_sub _ _
        _ ≤ _ := by rw [abs_mul, abs_two]; linarith [abs_add_le (coordSum x) (coordSum y)]
    have he : q x-q y =
        p*(coordSum x-coordSum y)+3/4*((coordSum x-coordSum y)*(coordSum x+coordSum y-2*S)) := by
      unfold q p seamQuadratic
      ring
    rw [he]
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul, abs_mul, abs_mul, abs_of_nonneg (by norm_num : (0:ℝ) ≤ 3/4)]
    calc
      _ ≤ |p| * (|x.1-y.1|+|x.2-y.2|) +
          3/4*((|x.1-y.1|+|x.2-y.2|)*(4+2*|S|)) :=
        add_le_add (mul_le_mul_of_nonneg_left hdiff (abs_nonneg _))
          (mul_le_mul_of_nonneg_left
            (mul_le_mul hdiff hsum (abs_nonneg _) (by positivity)) (by norm_num))
      _ = _ := by unfold L; ring
  have hLipdiff : IsLipschitzOnSquare (fun y => M.v a y - q y) := by
    obtain ⟨L,hL,hv⟩ := M.hLip a ha0
    obtain ⟨K,hK,hq⟩ := hLipq
    refine ⟨L+K,add_nonneg hL hK,fun x hx y hy => ?_⟩
    rw [show M.v a x-q x-(M.v a y-q y) = (M.v a x-M.v a y)-(q x-q y) by ring]
    exact (abs_sub _ _).trans (by rw [add_mul]; exact add_le_add (hv x hx y hy) (hq x hx y hy))
  have hLipw : IsLipschitzOnSquare w := by
    apply (ch2Local% VariationalGrounding square_lip_paste) (S := S)
      (show IsLipschitzOnSquare (fun _ => (0:ℝ)) from ⟨0,le_rfl,by simp⟩) hLipdiff
    · intro y hy hs
      rcases hs.eq_or_lt with he | he
      · change seamExtensionDiff a S (M.v a) y = 0
        rw [seamExtensionDiff, ite_eq_left he.ge, hEq y hy he]
        exact sub_self _
      · exact ite_eq_right he.not_ge
    · exact fun y _ hy => ite_eq_left hy
  have hWeak : IsWeaklyHarmonicOn B w := by
    intro φ hφ hc hsup
    let f := fun u y => (grad2D u y).1 * (grad2D φ y).1 + (grad2D u y).2 * (grad2D φ y).2
    have hsQ := hsup.trans hBall
    have hzero (y : ℝ × ℝ) (hy : y ∉ B) : φ y = 0 ∧ fderiv ℝ φ y = 0 :=
      ⟨Function.notMem_support.mp (fun h => hy (hsup (subset_tsupport _ h))),
       Function.notMem_support.mp (fun h => hy (hsup (support_fderiv_subset ℝ h)))⟩
    have hpe : (∫ y in E, φ y) = ∫ y in P, φ y := by
      symm
      apply setIntegral_eq_of_subset_of_forall_sdiff_eq_zero hP.measurableSet
        (show E ⊆ P from fun _ hy => hy.2.2)
      exact fun y hy => (hzero y (fun h => hy.2 (hEP ▸ ⟨h,hy.1⟩))).1
    have hqe : (∫ y in E, f q y) = ∫ y in P, f q y := by
      symm
      apply setIntegral_eq_of_subset_of_forall_sdiff_eq_zero hP.measurableSet
        (show E ⊆ P from fun _ hy => hy.2.2)
      intro y hy
      have hz' := (hzero y (fun h => hy.2 (hEP ▸ ⟨h,hy.1⟩))).2
      simp [f,grad2D,hz']
    have hQid : (∫ y in E, f q y) = -2*innerProfileDeriv a S*(∫ t : ℝ, φ (t,S-t)) -
        3*(∫ y in E, φ y) := by
      rw [hqe,hpe]
      exact seam_poisson hφ hc hsQ a S
    have hVid : (∫ y in E, f (M.v a) y) = -2*innerProfileDeriv a S*(∫ t : ℝ, φ (t,S-t)) -
        3*(∫ y in E, φ y) := H.hSingletonWeakPoisson hz φ hφ hc hsup
    have ht (j : ℝ × ℝ) : Continuous (fun y => fderiv ℝ φ y j) :=
      (hφ.continuous_fderiv one_ne_zero).clm_apply continuous_const
    have hi (j : ℝ × ℝ) {g : (ℝ × ℝ) → ℝ} (hg : IntegrableOn g unitOpenSquare volume) :
        IntegrableOn (fun y => g y*fderiv ℝ φ y j) E volume := by
      obtain ⟨C,hC⟩ := (hc.fderiv_apply ℝ j).exists_bound_of_continuous (ht j)
      have hm : IntegrableOn (fun y => g y*fderiv ℝ φ y j) unitOpenSquare volume :=
        hg.mul_bdd (ht j).aestronglyMeasurable (Eventually.of_forall hC)
      exact hm.mono_set (fun _ hy => hy.2.1)
    have hga := (ch6Local% gradientComponents) M ha0
    have hIV : IntegrableOn (f (M.v a)) E volume := (hi (1,0) hga.1).add (hi (0,1) hga.2)
    have hQcont : Continuous (grad2D q) := by
      have he : grad2D q = fun y =>
          ((innerProfileDeriv a S+3/2*(coordSum y-S)),(innerProfileDeriv a S+3/2*(coordSum y-S))) := by
        funext y
        rw [grad2D, (seam_grad a S y).fderiv]
        simp [sumCLM]
      rw [he]
      exact (continuous_const.add ((sum_cont.sub continuous_const).const_mul (3/2:ℝ))).prodMk
        (continuous_const.add ((sum_cont.sub continuous_const).const_mul (3/2:ℝ)))
    have hIQ : IntegrableOn (f q) E volume := by
      exact (hi (1,0) (hQcont.fst.continuousOn.integrableOn_compact square_compact |>.mono_set square_subset)).add
        (hi (0,1) (hQcont.snd.continuousOn.integrableOn_compact square_compact |>.mono_set square_subset))
    have hEw : (∫ y in E, f w y) = (∫ y in E, f (M.v a) y) - ∫ y in E, f q y := by
      rw [← integral_sub hIV hIQ]
      apply integral_congr_ae
      filter_upwards [ae_restrict_mem hE.measurableSet, ae_restrict_of_ae_restrict_of_subset
        (show E ⊆ unitOpenSquare from fun _ hy => hy.2.1)
        (M.hRademacher _ (M.hConv a ha0) (M.hCont a ha0) (M.hLip a ha0))] with y hy hd
      have he : w =ᶠ[nhds y] (fun z => M.v a z-q z) := by
        filter_upwards [hP.mem_nhds hy.2.2] with z hz'
        exact ite_eq_left (show S < coordSum z from hz').le
      have hf := (hd.hasFDerivAt.sub (seam_grad a S y)).congr_of_eventuallyEq he
      have hq' : HasFDerivAt q _ y := seam_grad a S y
      simp only [f, grad2D, hf.fderiv, hq'.fderiv, sub_apply]
      ring
    change (∫ y in B, f w y) = 0
    have hea : f w =ᵐ[volume.restrict B] P.indicator (f w) := by
      filter_upwards [ae_restrict_of_ae_restrict_of_subset hBall (square_ae_off S)] with y hy
      rcases lt_or_gt_of_ne hy with hlt | hgt
      · have he : w =ᶠ[nhds y] (fun _ => (0:ℝ)) := by
          filter_upwards [(isOpen_lt sum_cont continuous_const).mem_nhds hlt] with z hz'
          exact ite_eq_right (show coordSum z < S from hz').not_ge
        rw [Set.indicator_of_notMem (show y ∉ P from hlt.not_gt)]
        simp [f,grad2D,he.fderiv_eq]
      · rw [Set.indicator_of_mem (show y ∈ P from hgt)]
    rw [integral_congr_ae hea, integral_indicator hP.measurableSet, Measure.restrict_restrict hP.measurableSet,
      Set.inter_comm, ← hEP, hEw, hVid, hQid, sub_self]
  obtain ⟨L,hL,hLW⟩ := hLipw
  have he := H.hUniqueCont w ⟨L,hL,fun x hx y hy => hLW x (square_subset (hBall hx)) y
    (square_subset (hBall hy))⟩ hWeak ?_
  · apply hno
    intro y hy hs
    have h := he y hy
    change seamExtensionDiff a S (M.v a) y = 0 at h
    rw [seamExtensionDiff, ite_eq_left hs] at h
    exact sub_eq_zero.mp h
  · let V := B ∩ {y : ℝ × ℝ | coordSum y < S}
    have hv₀ : coordSum y₀ = S := hy₀.1.2
    refine ⟨V, hB.inter (isOpen_lt sum_cont continuous_const), ?_, fun _ hy => hy.1,
      fun y hy => ite_eq_right hy.2.not_ge⟩
    refine ⟨(y₀.1-r/4,y₀.2-r/4), ?_, ?_⟩
    · rw [Metric.mem_ball, Prod.dist_eq]
      simp [abs_of_pos hr]
      linarith
    · unfold coordSum at hv₀
      change y₀.1-r/4+(y₀.2-r/4) < S
      linarith

/-- 7. Ch. 7 §7.5 exact nonlinear tariff for paid equal-quantity goods (`0 ≤ p ≤ a - a_*`):
matches implemented transfer `(ae + y) ⋅ (p e) - v_a(y) = P_a(p, p)` on `C_{t_{a-p}}`, vanishes at `p = 0`,
has derivative `2 a + t_{a-p}`, and is strictly convex on `[0, a - a_*]`. -/
theorem ch7_exact_nonlinear_tariff_equal_quantity
    (M : Ch2OriginalModel) {a : ℝ} (ha : kappa (sSup (paidSWChordSums M.v)) < a) :
    let SStar := sSup (paidSWChordSums M.v)
    let aStar := kappa SStar
    equalQuantityTariff a 0 = 0 ∧
    (∀ p ∈ Set.Icc (0 : ℝ) (a - aStar), ∀ y ∈ swChord (exclCutoff (a - p)),
      (a + y.1) * p + (a + y.2) * p - M.v a y = equalQuantityTariff a p) ∧
    (∀ p ∈ Set.Ioo (0 : ℝ) (a - aStar),
      HasDerivAt (equalQuantityTariff a) (2 * a + exclCutoff (a - p)) p) ∧
    StrictMonoOn (fun p : ℝ => 2 * a + exclCutoff (a - p)) (Set.Icc (0 : ℝ) (a - aStar)) ∧
    StrictConvexOn ℝ (Set.Icc (0 : ℝ) (a - aStar)) (equalQuantityTariff a) := by
  dsimp only
  let S := sSup (paidSWChordSums M.v)
  let A := kappa S
  change A < a at ha
  obtain ⟨hS, _, hA, hcut⟩ := onset_bounds M
  change 0 < A at hA
  change exclCutoff A = S at hcut
  have ha0 := hA.trans ha
  have hparam (p : ℝ) (hp : p ∈ Set.Icc 0 (a-A)) : 0 < a-p :=
    hA.trans_le (by linarith [hp.2])
  have ht := (exclCutoff_spec_and_kappa_inv ha0.le).1
  have htar (p : ℝ) (hp : 0 ≤ a-p) :
      HasDerivAt (equalQuantityTariff a) (2*a + exclCutoff (a-p)) p := by
    let u := exclCutoff (a-p)
    have hu := (exclCutoff_spec_and_kappa_inv hp).1
    have hd := (cutoff_deriv hp).comp p ((hasDerivAt_id p).const_sub a)
    have hl := (Real.hasDerivAt_log (div_ne_zero hu.ne' ht.ne')).comp p (hd.div_const (exclCutoff a))
    unfold equalQuantityTariff
    convert (((hasDerivAt_id p).const_mul (2*a)).add
      (((hd.pow 2).sub_const (exclCutoff a ^ 2)).const_mul (3/8 : ℝ))).add
      (hl.const_mul (1/2 : ℝ)) using 1
    · rfl
    change 2*a + u = 2*a*1 + 3/8*(2*u^1*(-4*u^2/(2+3*u^2)*(-1))) +
      1/2*((u/exclCutoff a)⁻¹ * ((-4*u^2/(2+3*u^2)*(-1))/exclCutoff a))
    have hu' : u ≠ 0 := hu.ne'
    field_simp
    ring
  have hm : StrictMonoOn (fun p : ℝ => 2*a + exclCutoff (a-p)) (Set.Icc 0 (a-A)) := by
    intro p hp q hq hpq
    exact add_lt_add_right (cutoff_anti (hparam q hq).le (hparam p hp).le (by linarith)) _
  refine ⟨?_, ?_, ?_, hm, ?_⟩
  · simp [equalQuantityTariff, ht.ne']
  · intro p hp y hy
    have hp0 := hparam p hp
    have hpa : a-p ≤ a := by linarith [hp.1]
    have hAp : A ≤ a-p := by linarith [hp.2]
    have hle : exclCutoff (a-p) ≤ S :=
      hcut ▸ cutoff_anti.antitoneOn hA.le hp0.le hAp
    have hs : coordSum y = exclCutoff (a-p) := hy.2
    rw [onset_continuation M a ha.le y hy.1, continuationProfile,
      ite_eq_left (hs ▸ hle), hs]
    rcases hp.1.eq_or_lt with he | hpos
    · subst p
      simp [equalQuantityTariff, innerProfile, ht.ne']
    · have hlt := cutoff_anti hp0.le ha0.le (show a-p < a by linarith)
      rw [innerProfile, ite_eq_right hlt.not_ge]
      unfold equalQuantityTariff
      have hq := (exclCutoff_spec_and_kappa_inv hp0.le).2.2.1
      have hqt := (exclCutoff_spec_and_kappa_inv ha0.le).2.2.1
      unfold coordSum at hs
      nlinarith only [hq, hqt, congrArg (fun x => p*x) hs]
  · exact fun p hp => htar p (hparam p ⟨hp.1.le, hp.2.le⟩).le
  · apply StrictMonoOn.strictConvexOn_of_deriv (convex_Icc 0 (a-A))
    · exact fun p hp => (htar p (hparam p hp).le).continuousAt.continuousWithinAt
    · rw [interior_Icc]
      intro p hp q hq hpq
      have hp' : p ∈ Set.Icc 0 (a-A) := ⟨hp.1.le, hp.2.le⟩
      have hq' : q ∈ Set.Icc 0 (a-A) := ⟨hq.1.le, hq.2.le⟩
      rw [(htar p (hparam p hp').le).deriv, (htar q (hparam q hq').le).deriv]
      exact hm hp' hq' hpq

end F06FormalEconLab.Ch7
