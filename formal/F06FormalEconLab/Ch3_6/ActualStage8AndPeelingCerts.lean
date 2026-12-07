import F06FormalEconLab.Bridges.Ch2ToCh3ProjectionBridge
import F06FormalEconLab.Ch3_6.RationalCertKernel
import F06FormalEconLab.Ch4.NortheastDiskDefs
import F06FormalEconLab.Ch4.NortheastDiskCore

namespace F06FormalEconLab.Ch3_6
open F06FormalEconLab.Ch2 F06FormalEconLab.Ch3 F06FormalEconLab.Ch4 F06FormalEconLab.Bridges

/-- Verified 2026-12-06 19:17 BJT Chapter 2–3 baseline certificate bracket (independent of §4.5):
local convex-hull slopes lower bound `S_* > 57622/100000` (independently replayed in Wave 26
from raw meshes and Round 4 `0.56994` anchor) paired with Stage 8 Ch. 2–3 upper bound
`S_* < 59239703/100000000` (repaired Stage 8 margin `> 2.56004e-12` after `direct-hinges.json` norm fix),
verified via `checkBracketTransferQ` to yield
`a_* ∈ (9471972765415373/23695881200000000, 2509778837/5762200000)` with width `< 0.0358284`,
connecting directly into `M : Ch2OriginalModel` regime classification (`hlS`/`hSu` supplied as hypotheses). -/
theorem dec6_1917_ch23_baseline_bracket_verified
    (M : Ch2OriginalModel)
    (hlS : (57622 / 100000 : ℝ) < sSup (paidSWChordSums M.v))
    (hSu : sSup (paidSWChordSums M.v) < (59239703 / 100000000 : ℝ)) :
    let SStar := sSup (paidSWChordSums M.v)
    let aStar := kappa SStar
    let aLo : ℝ := ((9471972765415373 / 23695881200000000 : ℚ) : ℝ)
    let aHi : ℝ := ((2509778837 / 5762200000 : ℚ) : ℝ)
    kappa (59239703 / 100000000 : ℝ) = aLo ∧
    kappa (57622 / 100000 : ℝ) = aHi ∧
    aLo < aStar ∧ aStar < aHi ∧
    0 < aHi - aLo ∧ aHi - aLo < (358284 / 10000000 : ℝ) ∧
    (∀ a : ℝ, aHi ≤ a → HasPaidTwoEndedChord (M.v a)) ∧
    (∀ a ∈ Set.Ioc (0 : ℝ) aLo, ¬ HasPaidTwoEndedChord (M.v a)) := by
  have hQ : checkBracketTransferQ (57622 / 100000) (59239703 / 100000000)
      (9471972765415373 / 23695881200000000) (2509778837 / 5762200000)
      (358284 / 10000000) = true := by
    norm_num [checkBracketTransferQ]
  have hBridge := ch2_rochet_chone_threshold_transfers_ch3_bracket M (by norm_num) hlS hSu
  have hSpecQ : Ch3ThresholdBracketSpec (sSup (paidSWChordSums M.v))
      (kappa (sSup (paidSWChordSums M.v)))
      ((57622 / 100000 : ℚ) : ℝ) ((59239703 / 100000000 : ℚ) : ℝ) := by
    simpa using hBridge.1
  have hXfer := checkBracketTransferQ_sound hQ hSpecQ
  dsimp only at hXfer hBridge ⊢
  obtain ⟨hkHi, hkLo, haLo, haHi, hw0, hwlt⟩ := hXfer
  have hCastLo : ((59239703 / 100000000 : ℚ) : ℝ) = (59239703 / 100000000 : ℝ) := by push_cast; rfl
  have hCastHi : ((57622 / 100000 : ℚ) : ℝ) = (57622 / 100000 : ℝ) := by push_cast; rfl
  have hkHi' : kappa (59239703 / 100000000 : ℝ) = ((9471972765415373 / 23695881200000000 : ℚ) : ℝ) := by
    rwa [← hCastLo]
  have hkLo' : kappa (57622 / 100000 : ℝ) = ((2509778837 / 5762200000 : ℚ) : ℝ) := by
    rwa [← hCastHi]
  have hwlt' : ((2509778837 / 5762200000 : ℚ) : ℝ) - ((9471972765415373 / 23695881200000000 : ℚ) : ℝ) <
      (358284 / 10000000 : ℝ) := by
    simpa using hwlt
  refine ⟨hkHi', hkLo', haLo, haHi, hw0, hwlt', ?_, ?_⟩
  · intro a ha
    exact hBridge.2.2.2.2.1 a (by linarith [hkLo'])
  · intro a ha
    exact hBridge.2.2.2.2.2 a ⟨ha.1, by linarith [hkHi', ha.2]⟩

/-- Verified 2026-12-06 23:36 BJT §4.5-conditional Paid-Prefix Peeling certificate rows
(`F06_STAGE6_PAID_PREFIX_PEELING_20261206.zip / paid_prefix_peeling_exact.json`):
all 3 recursive peeling iterations `(0.57634877 -> 0.57635532 -> 0.57635535)` pass exact
outward-rounded rational Moreau margin positivity `rHi * nHi < mMinusC0Lo^2` inside Lean's kernel,
proving `0 < (M - c₀) - √(R * N)` for any `(M - c₀, R, N)` enclosed by these rational witness bounds. -/
theorem paid_prefix_peeling_three_steps_margin_verified
    {M_sub_c0_0 R_0 N_0 M_sub_c0_1 R_1 N_1 M_sub_c0_2 R_2 N_2 : ℝ}
    (h0M : ((172643524070843 / 500000000000000000 : ℚ) : ℝ) ≤ M_sub_c0_0)
    (h0R0 : 0 ≤ R_0) (h0R : R_0 ≤ ((24171083919 / 25000000000000000 : ℚ) : ℝ))
    (h0N0 : 0 ≤ N_0) (h0N : N_0 ≤ ((12331174760209261 / 100000000000000000 : ℚ) : ℝ))
    (h1M : ((17264222343951 / 50000000000000000 : ℚ) : ℝ) ≤ M_sub_c0_1)
    (h1R0 : 0 ≤ R_1) (h1R : R_1 ≤ ((241708952403 / 250000000000000000 : ℚ) : ℝ))
    (h1N0 : 0 ≤ N_1) (h1N : N_1 ≤ ((4932429274752791 / 40000000000000000 : ℚ) : ℝ))
    (h2M : ((69056887732393 / 200000000000000000 : ℚ) : ℝ) ≤ M_sub_c0_2)
    (h2R0 : 0 ≤ R_2) (h2R : R_2 ≤ ((483417887459 / 500000000000000000 : ℚ) : ℝ))
    (h2N0 : 0 ≤ N_2) (h2N : N_2 ≤ ((6165536360480477 / 50000000000000000 : ℚ) : ℝ)) :
    0 < M_sub_c0_0 - Real.sqrt (R_0 * N_0) ∧
    0 < M_sub_c0_1 - Real.sqrt (R_1 * N_1) ∧
    0 < M_sub_c0_2 - Real.sqrt (R_2 * N_2) := by
  have q0 : checkSignedMarginPosQ (172643524070843 / 500000000000000000)
      (24171083919 / 25000000000000000) (12331174760209261 / 100000000000000000) = true := by
    norm_num [checkSignedMarginPosQ]
  have q1 : checkSignedMarginPosQ (17264222343951 / 50000000000000000)
      (241708952403 / 250000000000000000) (4932429274752791 / 40000000000000000) = true := by
    norm_num [checkSignedMarginPosQ]
  have q2 : checkSignedMarginPosQ (69056887732393 / 200000000000000000)
      (483417887459 / 500000000000000000) (6165536360480477 / 50000000000000000) = true := by
    norm_num [checkSignedMarginPosQ]
  exact ⟨checkSignedMarginPosQ_sound q0 h0M h0R0 h0R h0N0 h0N,
    checkSignedMarginPosQ_sound q1 h1M h1R0 h1R h1N0 h1N,
    checkSignedMarginPosQ_sound q2 h2M h2R0 h2R h2N0 h2N⟩

/-- Verified 2026-12-06 23:36 BJT §4.5-conditional endpoint transfer combining full-ancestry quartic +
Paid-Prefix Peeling (`S_* > 11527107/20000000 = 0.57635535`, explicitly requiring both §4.5 weak Poisson
`ΔU = 3` and matching normal trace `(p - F) · n = 0` on the physical upper walls) with repaired Stage 8 §4.5
upper bound (`S_* < 29619683/50000000`, margin `> 5.18762e-12`), yielding
`a_* ∈ (2368023136938533/5923936600000000, 401377412631653/922168560000000)` with width `< 0.0355158`,
strictly separated from the Ch. 2–3 baseline branch (`hlS`/`hSu` remain explicit real hypotheses). -/
theorem paid_prefix_peeling_ch45_bracket_verified
    (M : Ch2OriginalModel)
    (hlS : (11527107 / 20000000 : ℝ) < sSup (paidSWChordSums M.v))
    (hSu : sSup (paidSWChordSums M.v) < (29619683 / 50000000 : ℝ)) :
    let SStar := sSup (paidSWChordSums M.v)
    let aStar := kappa SStar
    let aLo : ℝ := ((2368023136938533 / 5923936600000000 : ℚ) : ℝ)
    let aHi : ℝ := ((401377412631653 / 922168560000000 : ℚ) : ℝ)
    kappa (29619683 / 50000000 : ℝ) = aLo ∧
    kappa (11527107 / 20000000 : ℝ) = aHi ∧
    aLo < aStar ∧ aStar < aHi ∧
    0 < aHi - aLo ∧ aHi - aLo < (355158 / 10000000 : ℝ) ∧
    (∀ a : ℝ, aHi ≤ a → HasPaidTwoEndedChord (M.v a)) ∧
    (∀ a ∈ Set.Ioc (0 : ℝ) aLo, ¬ HasPaidTwoEndedChord (M.v a)) := by
  have hQ : checkBracketTransferQ (11527107 / 20000000) (29619683 / 50000000)
      (2368023136938533 / 5923936600000000) (401377412631653 / 922168560000000)
      (355158 / 10000000) = true := by
    norm_num [checkBracketTransferQ]
  have hBridge := ch2_rochet_chone_threshold_transfers_ch3_bracket M (by norm_num) hlS hSu
  have hSpecQ : Ch3ThresholdBracketSpec (sSup (paidSWChordSums M.v))
      (kappa (sSup (paidSWChordSums M.v)))
      ((11527107 / 20000000 : ℚ) : ℝ) ((29619683 / 50000000 : ℚ) : ℝ) := by
    simpa using hBridge.1
  have hXfer := checkBracketTransferQ_sound hQ hSpecQ
  dsimp only at hXfer hBridge ⊢
  obtain ⟨hkHi, hkLo, haLo, haHi, hw0, hwlt⟩ := hXfer
  have hCastLo : ((29619683 / 50000000 : ℚ) : ℝ) = (29619683 / 50000000 : ℝ) := by push_cast; rfl
  have hCastHi : ((11527107 / 20000000 : ℚ) : ℝ) = (11527107 / 20000000 : ℝ) := by push_cast; rfl
  have hkHi' : kappa (29619683 / 50000000 : ℝ) = ((2368023136938533 / 5923936600000000 : ℚ) : ℝ) := by
    rwa [← hCastLo]
  have hkLo' : kappa (11527107 / 20000000 : ℝ) = ((401377412631653 / 922168560000000 : ℚ) : ℝ) := by
    rwa [← hCastHi]
  have hwlt' : ((401377412631653 / 922168560000000 : ℚ) : ℝ) -
      ((2368023136938533 / 5923936600000000 : ℚ) : ℝ) < (355158 / 10000000 : ℝ) := by
    simpa using hwlt
  refine ⟨hkHi', hkLo', haLo, haHi, hw0, hwlt', ?_, ?_⟩
  · intro a ha
    exact hBridge.2.2.2.2.1 a (by linarith [hkLo'])
  · intro a ha
    exact hBridge.2.2.2.2.2 a ⟨ha.1, by linarith [hkHi', ha.2]⟩

/-- Independent §4.5 interior-only cubic barycentric NE-disk cross-check bracket (`57630/100000 < S_* < 29619683/50000000`,
using interior `ΔU = 3` on `B_{1/2}(1,1)` without physical upper-wall trace boundary terms), yielding
`a_* ∈ (2368023136938533/5923936600000000, 100363493/230520000)` with width `< 0.0356406` (`(0.39973809, 0.43537868)`). -/
theorem pro_cubic_ne_disk_ch45_bracket_verified
    (M : Ch2OriginalModel)
    (hlS : (57630 / 100000 : ℝ) < sSup (paidSWChordSums M.v))
    (hSu : sSup (paidSWChordSums M.v) < (29619683 / 50000000 : ℝ)) :
    let SStar := sSup (paidSWChordSums M.v)
    let aStar := kappa SStar
    let aLo : ℝ := ((2368023136938533 / 5923936600000000 : ℚ) : ℝ)
    let aHi : ℝ := ((100363493 / 230520000 : ℚ) : ℝ)
    kappa (29619683 / 50000000 : ℝ) = aLo ∧
    kappa (57630 / 100000 : ℝ) = aHi ∧
    aLo < aStar ∧ aStar < aHi ∧
    0 < aHi - aLo ∧ aHi - aLo < (356406 / 10000000 : ℝ) ∧
    (∀ a : ℝ, aHi ≤ a → HasPaidTwoEndedChord (M.v a)) ∧
    (∀ a ∈ Set.Ioc (0 : ℝ) aLo, ¬ HasPaidTwoEndedChord (M.v a)) := by
  have hQ : checkBracketTransferQ (57630 / 100000) (29619683 / 50000000)
      (2368023136938533 / 5923936600000000) (100363493 / 230520000)
      (356406 / 10000000) = true := by
    norm_num [checkBracketTransferQ]
  have hBridge := ch2_rochet_chone_threshold_transfers_ch3_bracket M (by norm_num) hlS hSu
  have hSpecQ : Ch3ThresholdBracketSpec (sSup (paidSWChordSums M.v))
      (kappa (sSup (paidSWChordSums M.v)))
      ((57630 / 100000 : ℚ) : ℝ) ((29619683 / 50000000 : ℚ) : ℝ) := by
    simpa using hBridge.1
  have hXfer := checkBracketTransferQ_sound hQ hSpecQ
  dsimp only at hXfer hBridge ⊢
  obtain ⟨hkHi, hkLo, haLo, haHi, hw0, hwlt⟩ := hXfer
  have hCastLo : ((29619683 / 50000000 : ℚ) : ℝ) = (29619683 / 50000000 : ℝ) := by push_cast; rfl
  have hCastHi : ((57630 / 100000 : ℚ) : ℝ) = (57630 / 100000 : ℝ) := by push_cast; rfl
  have hkHi' : kappa (29619683 / 50000000 : ℝ) = ((2368023136938533 / 5923936600000000 : ℚ) : ℝ) := by
    rwa [← hCastLo]
  have hkLo' : kappa (57630 / 100000 : ℝ) = ((100363493 / 230520000 : ℚ) : ℝ) := by
    rwa [← hCastHi]
  have hwlt' : ((100363493 / 230520000 : ℚ) : ℝ) -
      ((2368023136938533 / 5923936600000000 : ℚ) : ℝ) < (356406 / 10000000 : ℝ) := by
    simpa using hwlt
  refine ⟨hkHi', hkLo', haLo, haHi, hw0, hwlt', ?_, ?_⟩
  · intro a ha
    exact hBridge.2.2.2.2.1 a (by linarith [hkLo'])
  · intro a ha
    exact hBridge.2.2.2.2.2 a ⟨ha.1, by linarith [hkHi', ha.2]⟩

end F06FormalEconLab.Ch3_6
