import F06FormalEconLab.Ch2.RochetChoneVariational
import F06FormalEconLab.Ch2.VariationalGrounding
import F06FormalEconLab.Ch3.ProjectionCertDefs
import F06FormalEconLab.Ch3.ProjectionCertCore

namespace F06FormalEconLab.Bridges
open F06FormalEconLab.Ch2 F06FormalEconLab.Ch3

/-- Grounded Ch. 2 → Ch. 3 projection bridge: the exact critical threshold `SStar := sSup (paidSWChordSums M.v)`
and `aStar := kappa SStar` produced by `unique_critical_threshold_of_rochet_chone M` automatically satisfy
`0 < SStar < √(2/3)` and transfer any verified rational cut bracket `(l, u)` around `SStar` into strict
rational bounds for `aStar` together with the regime classification of `M.v a`. -/
theorem ch2_rochet_chone_threshold_transfers_ch3_bracket
    (M : Ch2OriginalModel) {l u : ℝ}
    (hl : 0 < l)
    (hlS : l < sSup (paidSWChordSums M.v))
    (hSu : sSup (paidSWChordSums M.v) < u) :
    let SStar := sSup (paidSWChordSums M.v)
    let aStar := kappa SStar
    Ch3ThresholdBracketSpec SStar aStar l u ∧
    kappa u < aStar ∧ aStar < kappa l ∧ 0 < kappa l - kappa u ∧
    (∀ a : ℝ, kappa l ≤ a → HasPaidTwoEndedChord (M.v a)) ∧
    (∀ a ∈ Set.Ioc (0 : ℝ) (kappa u), ¬ HasPaidTwoEndedChord (M.v a)) := by
  have hMain := unique_critical_threshold_of_rochet_chone M
  dsimp only at hMain ⊢
  obtain ⟨_, _, _, _, hPaid, _, hNoChord, _⟩ := hMain
  have hSpec : Ch3ThresholdBracketSpec (sSup (paidSWChordSums M.v))
      (kappa (sSup (paidSWChordSums M.v))) l u := ⟨hl, hlS, hSu, rfl⟩
  obtain ⟨hLo, hHi, hWidth⟩ :=
    ch3_bracket_transfer_to_aStar_and_cutTraceMoment_nonneg.1 _ _ l u hSpec
  refine ⟨hSpec, hLo, hHi, hWidth, ?_, ?_⟩
  · intro a ha
    have hgt : kappa (sSup (paidSWChordSums M.v)) < a := lt_of_lt_of_le hHi ha
    have hmem : a ∈ paidChordParams M.v := hPaid.symm ▸ hgt
    exact hmem.2
  · intro a ha
    exact hNoChord a ⟨ha.1, le_trans ha.2 hLo.le⟩

/-- Unconditional Ch. 3 Moreau cone-projection soundness paired with `ch2_rochet_chone_threshold_transfers_ch3_bracket`:
validates the continuum shifted field `ch3ShiftedField b`, the exact Moreau midpoint ball containment,
and nonnegativity of convex even cut-trace moments on `[-b, b]`. -/
theorem ch2_rochet_chone_moreau_and_cutTrace_bundle
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {K : Set E} {f p g ξ : E}
    (hCone : IsConvexCone K) (hProj : IsConeProjection K f p)
    (hg : g ∈ K) (hξ : ξ ∈ polarCone K)
    {b : ℝ} (hb : 0 < b) {u : ℝ → ℝ}
    (huCont : ContinuousOn u (Set.Icc (-b) b))
    (huConv : ConvexOn ℝ (Set.Icc (-b) b) u)
    (heven : ∀ d ∈ Set.Icc (-b) b, u (-d) = u d) :
    ‖p - (1 / 2 : ℝ) • (f + g - ξ)‖ ^ 2 ≤
      (moreauGapSq f g ξ - 2 * inner ℝ g ξ) / 4 ∧
    (0 ≤ ch3CutTraceMoment b u ∧
      (ch3CutTraceMoment b u = 0 ↔ ∀ d ∈ Set.Icc (-b) b, u d = u 0)) := by
  have hM := coneProjection_orthogonality_and_moreau_gap hCone hProj hg hξ
  have hT := ch3_bracket_transfer_to_aStar_and_cutTraceMoment_nonneg.2 b u hb huCont huConv
  exact ⟨hM.2.2.2.2.1, hT.1, hT.2 heven⟩

end F06FormalEconLab.Bridges
