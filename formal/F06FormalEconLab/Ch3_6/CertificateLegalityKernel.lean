import F06FormalEconLab.Ch3_6.RationalCertKernel
import F06FormalEconLab.Ch3_6.ActualStage8AndPeelingCerts

namespace F06FormalEconLab.Ch3_6
open F06FormalEconLab.Ch2 F06FormalEconLab.Ch3

/-- Pointwise evaluation of a finite list of rational affine planes `(c, p₁, p₂)`
modeling the Ch. 3.6 P1/max-affine primal candidate `U_h(y) = max_i (c_i + p_{i,1} y₁ + p_{i,2} y₂)`. -/
def evalMaxAffine (planes : List (ℚ × ℚ × ℚ)) (y : ℝ × ℝ) : ℝ :=
  match planes with
  | [] => 0
  | [(c, p₁, p₂)] => (c : ℝ) + (p₁ : ℝ) * y.1 + (p₂ : ℝ) * y.2
  | (c, p₁, p₂) :: rest =>
      max ((c : ℝ) + (p₁ : ℝ) * y.1 + (p₂ : ℝ) * y.2) (evalMaxAffine rest y)

private theorem affinePlane_convex (c p₁ p₂ : ℚ) :
    ConvexOn ℝ Set.univ (fun y : ℝ × ℝ => (c : ℝ) + (p₁ : ℝ) * y.1 + (p₂ : ℝ) * y.2) := by
  refine ⟨convex_univ, fun x _ y _ a b _ _ hab => ?_⟩
  have heq : (c : ℝ) + (p₁ : ℝ) * (a • x + b • y).1 + (p₂ : ℝ) * (a • x + b • y).2 =
      a • ((c : ℝ) + (p₁ : ℝ) * x.1 + (p₂ : ℝ) * x.2) +
      b • ((c : ℝ) + (p₁ : ℝ) * y.1 + (p₂ : ℝ) * y.2) := by
    simp only [Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
    linear_combination -(c : ℝ) * hab
  exact heq.le

/-- Global convexity on `Set.univ` of any finite maximum of rational affine planes `evalMaxAffine`. -/
theorem evalMaxAffine_convex (planes : List (ℚ × ℚ × ℚ)) :
    ConvexOn ℝ Set.univ (evalMaxAffine planes) := by
  induction planes with
  | nil => exact convexOn_const 0 convex_univ
  | cons hd tl ih =>
    rcases hd with ⟨c, p₁, p₂⟩
    cases tl with
    | nil => exact affinePlane_convex c p₁ p₂
    | cons hd2 tl2 => exact (affinePlane_convex c p₁ p₂).sup ih

/-- Computable exact rational edge-normal slope-jump check for two adjacent triangles sharing
directed edge `A → B`: checks `0 ≤ (g_R - g_L) ⋅ (B_y - A_y, -(B_x - A_x))`,
certifying piecewise-affine P1 primal convexity across every interior triangulation edge. -/
def checkEdgeNormalSlopeJumpQ (ax ay bx by_ gL1 gL2 gR1 gR2 : ℚ) : Bool :=
  decide (0 ≤ (gR1 - gL1) * (by_ - ay) - (gR2 - gL2) * (bx - ax))

theorem checkEdgeNormalSlopeJumpQ_sound {ax ay bx by_ gL1 gL2 gR1 gR2 : ℚ}
    (h : checkEdgeNormalSlopeJumpQ ax ay bx by_ gL1 gL2 gR1 gR2 = true) :
    0 ≤ (((gR1 : ℝ) - gL1) * (by_ - ay) - ((gR2 : ℝ) - gL2) * (bx - ax)) := by
  simp only [checkEdgeNormalSlopeJumpQ, decide_eq_true_eq] at h
  exact_mod_cast h

/-- Computable exact rational zero normal-traction check `T · n = 0` for a symmetric 2×2 stress
tensor `T = [[t11, t12], [t12, t22]]` along a fixed physical wall with normal `(nx, ny)`. -/
def checkFixedWallZeroTractionQ (t11 t12 t22 nx ny : ℚ) : Bool :=
  decide (t11 * nx + t12 * ny = 0 ∧ t12 * nx + t22 * ny = 0)

theorem checkFixedWallZeroTractionQ_sound {t11 t12 t22 nx ny : ℚ}
    (h : checkFixedWallZeroTractionQ t11 t12 t22 nx ny = true) :
    (t11 : ℝ) * nx + (t12 : ℝ) * ny = 0 ∧
    (t12 : ℝ) * nx + (t22 : ℝ) * ny = 0 := by
  simp only [checkFixedWallZeroTractionQ, decide_eq_true_eq] at h
  exact ⟨by exact_mod_cast h.1, by exact_mod_cast h.2⟩

/-- Soundness of the §4.5 Poisson orthogonal squared-error credit `2 * D_lo ≤ 2 * ‖e_perp‖²`
used in `stage8/replay8.py` line 65 (`value = lo + high + 2 * poisson`):
since an orthogonal projection residual satisfies `‖e‖² = ‖e_par‖² + ‖e_perp‖²`, any certified
lower bound `0 ≤ D_lo ≤ ‖e_perp‖²` validly increases the pairing margin lower bound by `2 * D_lo`. -/
theorem poisson_orthogonal_debit_sound
    {mRaw highSq dPerpSq dPerpLo : ℝ}
    (hLo : 0 ≤ dPerpLo) (hBound : dPerpLo ≤ dPerpSq) :
    let _ := hLo
    mRaw + highSq + 2 * dPerpLo ≤ mRaw + highSq + 2 * dPerpSq := by
  linarith

/-- Exact kernel verification of the 3 Stage 8 trial-cut `lo` lower-margin entries from `stage8_bundle/stage8/results/final.json`:
`lo366` at cut `29619683/50000000` (`0.59239366`, where `poisson` flips strictly positive via `2 * poiss`),
`lo702` at cut `29619851/50000000` (`0.59239702`, still negative under `core`), and
`lo703` at cut `59239703/100000000` (`0.59239703`, where `core` turns strictly positive).
Historical note (Wave 26 erratum): the unadjusted `high` norm bound in `direct-hinges.json` understated the
exact centered squared norm by `~9.03210727e-13` (a score shift of `~4.51605363e-13 < 451606 / 10^18`).
See `stage8_repaired_hinge_norm_trial_cut_signs_verified` below for the conservatively repaired sign check. -/
theorem stage8_actual_trial_cut_signs_verified :
    let high : ℚ := 22615026246895095454553 / 250000000000000000000000000000
    let poiss : ℚ := 529837833848347579563 / 500000000000000000000000000000
    let lo366 : ℚ := -514266573345409577687465447000196001338052864552204365098894462828117033 /
      5555205451304022186671377440001500000000000000000000000000000000000000000000000
    let lo702 : ℚ := -502545482577130882493242345235822947309139981035346801805477563255192801 /
      5555236959896326131170964447445500000000000000000000000000000000000000000000000
    let lo703 : ℚ := -1005021193310081837102592959671278980577404739008137231213232814400093553 /
      11110474107343796928678235960411500000000000000000000000000000000000000000000000
    (lo366 + high < 0) ∧
    (lo366 + high + 2 * poiss =
      31327098736946567209048273510487760858127078160330901105537171882967 /
      5555205451304022186671377440001500000000000000000000000000000000000000000000000) ∧
    (0 < lo366 + high + 2 * poiss) ∧
    (lo702 + high < 0) ∧
    (lo703 + high =
      33460902031457932465956972750061017362149413577006786767185599906447 /
      11110474107343796928678235960411500000000000000000000000000000000000000000000000) ∧
    (0 < lo703 + high) := by
  norm_num

/-- Wave 26 conservatively repaired Stage 8 sign verification accounting for the `direct-hinges.json`
centered squared-norm understatement (`half_overstatement < delta = 451606 / 10^18`): both winning upper
endpoints retain strict positive rational separation (`> 2.56004e-12` Core and `> 5.18762e-12` Poisson). -/
theorem stage8_repaired_hinge_norm_trial_cut_signs_verified :
    let delta : ℚ := 451606 / 10 ^ 18
    let high : ℚ := 22615026246895095454553 / 250000000000000000000000000000
    let poiss : ℚ := 529837833848347579563 / 500000000000000000000000000000
    let lo366 : ℚ := -514266573345409577687465447000196001338052864552204365098894462828117033 /
      5555205451304022186671377440001500000000000000000000000000000000000000000000000
    let lo702 : ℚ := -502545482577130882493242345235822947309139981035346801805477563255192801 /
      5555236959896326131170964447445500000000000000000000000000000000000000000000000
    let lo703 : ℚ := -1005021193310081837102592959671278980577404739008137231213232814400093553 /
      11110474107343796928678235960411500000000000000000000000000000000000000000000000
    (lo366 - delta + high < 0) ∧
    ((518762 : ℚ) / 10 ^ 17 < lo366 - delta + high + 2 * poiss) ∧
    (lo702 - delta + high < 0) ∧
    ((256004 : ℚ) / 10 ^ 17 < lo703 - delta + high) := by
  norm_num

end F06FormalEconLab.Ch3_6
