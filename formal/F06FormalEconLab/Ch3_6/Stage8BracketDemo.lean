import F06FormalEconLab.Foundations.M1ThresholdAndWelfare
import F06FormalEconLab.Ch2.ThresholdDefs
import F06FormalEconLab.Ch2.ThresholdMain
import F06FormalEconLab.Ch2.RochetChoneVariational
import F06FormalEconLab.Ch2.VariationalGrounding
import F06FormalEconLab.Ch3.ProjectionCertDefs
import F06FormalEconLab.Ch3.ProjectionCertCore
import F06FormalEconLab.Ch4.NortheastDiskDefs
import F06FormalEconLab.Ch4.NortheastDiskCore
import F06FormalEconLab.Ch6_4.OpenEdgeDefs
import F06FormalEconLab.Ch6_4.Ch64MainDefs
import F06FormalEconLab.Ch6_4.Ch64Main
import F06FormalEconLab.Bridges.Ch2ToCh64BridgeDefs
import F06FormalEconLab.Bridges.Ch2ToCh64Bridge
import F06FormalEconLab.Ch6.MarginalProfitDefs
import F06FormalEconLab.Ch6.MarginalProfitCore
import F06FormalEconLab.Ch7.WelfarePhaseTransitionDefs
import F06FormalEconLab.Ch7.WelfarePhaseTransitionCore

namespace F06FormalEconLab.Ch3_6
open MeasureTheory
open F06FormalEconLab.Ch2 F06FormalEconLab.Ch3 F06FormalEconLab.Ch4
open F06FormalEconLab.Ch6 F06FormalEconLab.Ch7
open F06FormalEconLab.Ch6_4 F06FormalEconLab.Bridges

/-- 1. Exact Moreau midpoint error-ball radius equivalence (`‖m‖^2 - ⟨f, g⟩ = (gap - 2⟨g, ξ⟩)/4`
= `(1/4)‖g + ξ - f‖^2 - ⟨g, ξ⟩ = gap/2 - (1/4)‖g + ξ - f‖^2`), strict containment slack `-⟨g, ξ⟩ ≥ 0`,
and Hilbert-cone projection containment `‖p - m‖^2 ≤ R^2` (confirming Stage 1–8 numerical formulas). -/
theorem moreau_midpoint_ball_exact_radius_identity
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (f g ξ : E) :
    let m : E := (1 / 2 : ℝ) • (f + g - ξ)
    let Rsq : ℝ := ‖m‖ ^ 2 - inner ℝ f g
    Rsq = (moreauGapSq f g ξ - 2 * inner ℝ g ξ) / 4 ∧
    Rsq = (1 / 4 : ℝ) * ‖g + ξ - f‖ ^ 2 - inner ℝ g ξ ∧
    Rsq = moreauGapSq f g ξ / 2 - (1 / 4 : ℝ) * ‖g + ξ - f‖ ^ 2 ∧
    Rsq - ‖g - m‖ ^ 2 = -inner ℝ g ξ ∧
    ∀ {K : Set E} {p : E}, IsConvexCone K → IsConeProjection K f p →
      g ∈ K → ξ ∈ polarCone K →
      0 ≤ Rsq - ‖g - m‖ ^ 2 ∧ ‖p - m‖ ^ 2 ≤ Rsq := by
  dsimp only
  have hRadius :
      ‖(1 / 2 : ℝ) • (f + g - ξ)‖ ^ 2 - inner ℝ f g =
        (moreauGapSq f g ξ - 2 * inner ℝ g ξ) / 4 := by
    simp only [moreauGapSq, ← real_inner_self_eq_norm_sq, inner_sub_left, inner_sub_right,
      inner_add_left, inner_add_right, real_inner_smul_right,
      real_inner_comm]
    ring
  have hMid :
      ‖g - (1 / 2 : ℝ) • (f + g - ξ)‖ ^ 2 = (1 / 4 : ℝ) * ‖g + ξ - f‖ ^ 2 := by
    simp only [← real_inner_self_eq_norm_sq, inner_sub_left, inner_sub_right,
      inner_add_left, inner_add_right, real_inner_smul_right,
      real_inner_comm]
    ring
  have hSlack :
      ‖(1 / 2 : ℝ) • (f + g - ξ)‖ ^ 2 - inner ℝ f g -
        ‖g - (1 / 2 : ℝ) • (f + g - ξ)‖ ^ 2 = -inner ℝ g ξ := by
    rw [hRadius, hMid, moreauGapSq]
    ring
  refine ⟨hRadius, ?_, ?_, hSlack, ?_⟩
  · rw [hRadius, moreauGapSq]
    ring
  · rw [hRadius, moreauGapSq]
    ring
  · intro K p hCone hProj hg hξ
    have hPolar : inner ℝ ξ g ≤ 0 := hξ g hg
    refine ⟨?_, ?_⟩
    · rw [hSlack, real_inner_comm]
      exact neg_nonneg.mpr hPolar
    · rw [hRadius]
      exact (coneProjection_orthogonality_and_moreau_gap hCone hProj hg hξ).2.2.2.2.1

/-- 2. Stage 8 baseline Chapter 2–3 rigorous interval demo:
`S_* ∈ (28789/50000, 59239703/100000000)` transfers via `κ` to
`a_* ∈ (9471972765415373/23695881200000000, 2513580437/5757800000)` (width `< 0.036822`),
strictly refining both Ch. 2 `(2949/100000, 2)` and Ch. 4 §4.6 `(ch4LowerBoundS, ch4UpperBoundA)`. -/
theorem stage8_ch23_bracket_transfer_and_width
    {SStar aStar : ℝ}
    (hSpec : Ch3ThresholdBracketSpec SStar aStar (28789 / 50000) (59239703 / 100000000)) :
    let l : ℝ := 28789 / 50000
    let u : ℝ := 59239703 / 100000000
    let aLo : ℝ := 9471972765415373 / 23695881200000000
    let aHi : ℝ := 2513580437 / 5757800000
    kappa u = aLo ∧
    kappa l = aHi ∧
    aLo < aStar ∧ aStar < aHi ∧
    0 < aHi - aLo ∧ aHi - aLo < 36822 / 1000000 ∧
    (2949 / 100000 : ℝ) < aLo ∧
    aHi < ch4UpperBoundA ∧
    ch4LowerBoundS < l ∧
    u < Real.sqrt (2 / 3) := by
  dsimp only
  have hLo : kappa (59239703 / 100000000) = 9471972765415373 / 23695881200000000 := by
    norm_num [kappa]
  have hHi : kappa (28789 / 50000) = 2513580437 / 5757800000 := by
    norm_num [kappa]
  obtain ⟨hLower, hUpper, hWidth⟩ :=
    ch3_bracket_transfer_to_aStar_and_cutTraceMoment_nonneg.1 _ _ _ _ hSpec
  simp only [hLo, hHi] at hLower hUpper hWidth
  have hLpos : 0 < ch4UpperBoundL := by unfold ch4UpperBoundL; positivity
  have hLsq : ch4UpperBoundL ^ 2 = 1 / 8 := by
    unfold ch4UpperBoundL
    rw [div_pow, mul_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
    norm_num
  have hLlo : (1 / 3 : ℝ) < ch4UpperBoundL := by nlinarith
  have hLhi : ch4UpperBoundL < 2 / 5 := by nlinarith
  refine ⟨hLo, hHi, hLower, hUpper, hWidth, by norm_num, by norm_num, ?_, ?_, ?_⟩
  · unfold ch4UpperBoundA
    apply (Real.lt_sqrt (by positivity)).2
    nlinarith only [hLhi, hLsq]
  · have hDisc : (2 : ℝ) < Real.sqrt (4 * (2 - ch4UpperBoundL) ^ 2 - 6) := by
      apply (Real.lt_sqrt (by norm_num)).2
      nlinarith only [hLhi, hLsq]
    unfold ch4LowerBoundS
    linarith only [hLlo, hDisc]
  · exact (Real.lt_sqrt (by positivity)).2 (by norm_num)

/-- 3. Stage 8 §4.5 Poisson enhanced rigorous interval demo:
`S_* ∈ (57587/100000, 29619683/50000000)` transfers via `κ` to
`a_* ∈ (2368023136938533/5923936600000000, 10051212293/23034800000)` (width `< 0.036611`),
strictly nested inside the Chapter 2–3 Stage 8 bracket. -/
theorem stage8_enhanced_ch45_bracket_transfer_and_width
    {SStar aStar : ℝ}
    (hSpec : Ch3ThresholdBracketSpec SStar aStar (57587 / 100000) (29619683 / 50000000)) :
    let l₂ : ℝ := 57587 / 100000
    let u₂ : ℝ := 29619683 / 50000000
    let aLo₂ : ℝ := 2368023136938533 / 5923936600000000
    let aHi₂ : ℝ := 10051212293 / 23034800000
    kappa u₂ = aLo₂ ∧
    kappa l₂ = aHi₂ ∧
    aLo₂ < aStar ∧ aStar < aHi₂ ∧
    0 < aHi₂ - aLo₂ ∧ aHi₂ - aLo₂ < 36611 / 1000000 ∧
    (28789 / 50000 : ℝ) < l₂ ∧ u₂ < (59239703 / 100000000 : ℝ) ∧
    (9471972765415373 / 23695881200000000 : ℝ) < aLo₂ ∧
    aHi₂ < (2513580437 / 5757800000 : ℝ) := by
  dsimp only
  have hLo : kappa (29619683 / 50000000) = 2368023136938533 / 5923936600000000 := by
    norm_num [kappa]
  have hHi : kappa (57587 / 100000) = 10051212293 / 23034800000 := by
    norm_num [kappa]
  obtain ⟨hLower, hUpper, hWidth⟩ :=
    ch3_bracket_transfer_to_aStar_and_cutTraceMoment_nonneg.1 _ _ _ _ hSpec
  simp only [hLo, hHi] at hLower hUpper hWidth
  exact ⟨hLo, hHi, hLower, hUpper, hWidth, by norm_num, by norm_num, by norm_num,
    by norm_num, by norm_num⟩

/-- 4. End-to-end Stage 8 regime certification demo on `M : Ch2OriginalModel`:
under the Stage 8 Ch. 2–3 bracket on `S_* = sSup (paidSWChordSums M.v)`,
every `a ≥ 436553/1000000` is certified supercritical (paid two-ended chord, triangular zero set,
and exact Ch. 7 marginal consumer surplus), while every `0 < a ≤ 399730/1000000` is certified subcritical
(no paid two-ended chord, and positive-area one-ended bunching under `Ch64BridgeInputs`). -/
theorem stage8_supercritical_and_subcritical_regime_demo
    (M : Ch2OriginalModel)
    (hBracket :
      (28789 / 50000 : ℝ) < sSup (paidSWChordSums M.v) ∧
      sSup (paidSWChordSums M.v) < (59239703 / 100000000 : ℝ)) :
    (∀ a : ℝ, (436553 / 1000000 : ℝ) ≤ a →
      kappa (sSup (paidSWChordSums M.v)) < a ∧
      HasPaidTwoEndedChord (M.v a) ∧
      unitZeroSet (M.v a) = swTriangle (exclCutoff a) ∧
      rcProfit a (M.v a) + rcConsumerSurplus (M.v a) + rcDeadweightLoss a (M.v a) =
        firstBestSurplus a ∧
      HasDerivAt (fun x => rcConsumerSurplus (M.v x))
        (1 - exclCutoff a + (exclCutoff a) ^ 3 / 6) a) ∧
    (∀ {a : ℝ} (ha : 0 < a), a ≤ (399730 / 1000000 : ℝ) →
      a < kappa (sSup (paidSWChordSums M.v)) ∧
      ¬ HasPaidTwoEndedChord (M.v a) ∧
      (Ch64BridgeInputs M a ha →
        0 < volume (oneEndedBunchingRegion a (shiftedUtility M.v a)))) := by
  let SStar := sSup (paidSWChordSums M.v)
  let aStar := kappa SStar
  have hSpec : Ch3ThresholdBracketSpec SStar aStar (28789 / 50000) (59239703 / 100000000) :=
    ⟨by norm_num, hBracket.1, hBracket.2, rfl⟩
  obtain ⟨_, _, hLower, hUpper, _⟩ := stage8_ch23_bracket_transfer_and_width hSpec
  obtain ⟨_, _, _, _, hPaid, _, hNoPaid, _⟩ := unique_critical_threshold_of_rochet_chone M
  constructor
  · intro a ha
    have hAbove : aStar < a :=
      hUpper.trans ((show (2513580437 / 5757800000 : ℝ) < 436553 / 1000000 by norm_num).trans_le ha)
    have hPos : 0 < a := (show (0 : ℝ) < 436553 / 1000000 by norm_num).trans_le ha
    have hMem : a ∈ paidChordParams M.v := hPaid.symm ▸ (show a ∈ Set.Ioi aStar from hAbove)
    exact ⟨hAbove, hMem.2,
      ((ch6_onset_iff_triangular_zeroSet_and_marginal_profit_excess M).2.1 a hAbove.le).1,
      (ch7_welfare_decomposition_and_euler_profit_eq_cost M hPos).2.2.2.2,
      ((ch7_supercritical_marginal_welfare_of_rochet_chone M).2.2.1 a hAbove).1⟩
  · intro a ha hLe
    have hBelow : a < aStar :=
      hLe.trans_lt ((show (399730 / 1000000 : ℝ) < 9471972765415373 / 23695881200000000 by
        norm_num).trans hLower)
    exact ⟨hBelow, hNoPaid a ⟨ha, hBelow.le⟩,
      positiveAreaOneEndedBunching_below_ch2_threshold M ha hBelow.le⟩

end F06FormalEconLab.Ch3_6
