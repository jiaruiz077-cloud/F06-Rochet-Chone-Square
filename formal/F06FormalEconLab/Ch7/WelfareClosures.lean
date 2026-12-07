import F06FormalEconLab.Ch7.WelfarePhaseTransitionDefs
import F06FormalEconLab.Ch7.WelfarePhaseTransitionCore

namespace F06FormalEconLab.Ch7
open MeasureTheory
open F06FormalEconLab.Ch2 F06FormalEconLab.Ch6

/-- Explicit derivative of the cutoff-area function `(1/2) * (exclCutoff a)^2`
linking `Ch. 7 §7.1` diagonal product coordinate density `-t_{a-p} t'_{a-p} = 4 t^3 / (2 + 3 t^2)`
directly to the signed rate of change of the excluded triangle Lebesgue measure `|T_{t_a}| = t_a^2 / 2`. -/
theorem ch7_cutoff_area_hasDerivAt
    {a : ℝ} (ha : 0 < a) :
    let t := exclCutoff a
    HasDerivAt (fun b => (exclCutoff b) ^ 2 / 2)
      (-(4 * t ^ 3 / (2 + 3 * t ^ 2))) a := by
  have hSpec := exclCutoff_spec_and_kappa_inv ha.le
  set t := exclCutoff a
  have hRadPos : 0 < 4 * a ^ 2 + 6 := by positivity
  have hInner : HasDerivAt (fun b : ℝ => 4 * b ^ 2 + 6) (8 * a) a := by
    have hp := ((hasDerivAt_pow 2 a).const_mul (4 : ℝ)).add_const (6 : ℝ)
    convert hp using 1
    ring
  have hSqrt : HasDerivAt (fun b : ℝ => Real.sqrt (4 * b ^ 2 + 6))
      (4 * a / Real.sqrt (4 * a ^ 2 + 6)) a := by
    have hs := hInner.sqrt hRadPos.ne'
    convert hs using 1
    field_simp
    ring
  have hSub : HasDerivAt (fun b : ℝ => Real.sqrt (4 * b ^ 2 + 6) - 2 * b)
      (4 * a / Real.sqrt (4 * a ^ 2 + 6) - 2) a := by
    have hb : HasDerivAt (fun b : ℝ => 2 * b) 2 a := by
      simpa using (hasDerivAt_id a).const_mul (2 : ℝ)
    exact hSqrt.sub hb
  have hQuo : HasDerivAt exclCutoff
      ((4 * a / Real.sqrt (4 * a ^ 2 + 6) - 2) / 3) a := by
    change HasDerivAt (fun b => (Real.sqrt (4 * b ^ 2 + 6) - 2 * b) / 3) _ a
    exact hSub.div_const 3
  have hRel : (4 * a / Real.sqrt (4 * a ^ 2 + 6) - 2) / 3 =
      -(4 * t ^ 2 / (2 + 3 * t ^ 2)) := by
    set R := Real.sqrt (4 * a ^ 2 + 6)
    have hRpos : 0 < R := Real.sqrt_pos.mpr hRadPos
    have hSq : R ^ 2 = 4 * a ^ 2 + 6 := Real.sq_sqrt hRadPos.le
    have hTdef : 3 * t = R - 2 * a := by
      change 3 * ((Real.sqrt (4 * a ^ 2 + 6) - 2 * a) / 3) = R - 2 * a
      ring
    have hMainEq : (3 / 2 : ℝ) * t ^ 2 + 2 * a * t = 1 := hSpec.2.2.1
    have hDen2 : 2 + 3 * t ^ 2 ≠ 0 := by positivity
    field_simp [hRpos.ne', hDen2]
    nlinarith [hTdef, hMainEq, hSq]
  rw [hRel] at hQuo
  have hSqD := (hQuo.pow 2).div_const 2
  convert hSqD using 1
  dsimp [t]
  ring

/-- Closure of `stage10b_ch7_welfare` (`iss-87c3d8892d97`):
integrating the diagonal product density `4 t_{a-p}^3 / (2 + 3 t_{a-p}^2)` across `0 ≤ p ≤ a - a_*`
equals `(exclCutoff a_* ^ 2 - exclCutoff a ^ 2) / 2`, which equals the exact Lebesgue measure
difference `(|T_{t_{a_*}}| - |T_{t_a}|) = |{y ∈ Q | t_a < y₁ + y₂ ≤ S_*}|` of the newly born
diagonal band. -/
theorem ch7_diagonal_band_density_integral_eq_area_diff
    {aStar a : ℝ} (haStar : 0 < aStar) (ha : aStar ≤ a) :
    let dens : ℝ → ℝ := fun p =>
      4 * (exclCutoff (a - p)) ^ 3 / (2 + 3 * (exclCutoff (a - p)) ^ 2)
    (∫ p in (0 : ℝ)..(a - aStar), dens p) =
      (exclCutoff aStar) ^ 2 / 2 - (exclCutoff a) ^ 2 / 2 := by
  intro dens
  let F : ℝ → ℝ := fun p => (exclCutoff (a - p)) ^ 2 / 2
  have hContCutoff : Continuous (fun p : ℝ => exclCutoff (a - p)) := by
    unfold exclCutoff
    refine Continuous.div_const ?_ 3
    exact (Continuous.sqrt (((continuous_const.sub continuous_id).pow 2).const_mul 4 |>.add continuous_const)).sub
      ((continuous_const.sub continuous_id).const_mul 2)
  have hCont : ContinuousOn dens (Set.Icc 0 (a - aStar)) := by
    refine ContinuousOn.div ?_ ?_ (fun p _ => ?_)
    · exact continuousOn_const.mul (hContCutoff.continuousOn.pow 3)
    · exact continuousOn_const.add (continuousOn_const.mul (hContCutoff.continuousOn.pow 2))
    · have hne : 2 + 3 * exclCutoff (a - p) ^ 2 ≠ 0 := by nlinarith [sq_nonneg (exclCutoff (a - p))]
      exact hne
  have hDeriv : ∀ p ∈ Set.uIcc (0 : ℝ) (a - aStar), HasDerivAt F (dens p) p := by
    intro p hp
    rw [Set.uIcc_of_le (sub_nonneg.mpr ha)] at hp
    have hap : 0 < a - p := by linarith [hp.2, haStar]
    have hBase : HasDerivAt (fun b => (exclCutoff b) ^ 2 / 2)
        (-(4 * (exclCutoff (a - p)) ^ 3 / (2 + 3 * (exclCutoff (a - p)) ^ 2))) (a - p) :=
      ch7_cutoff_area_hasDerivAt hap
    have hSub : HasDerivAt (fun x : ℝ => a - x) (-1) p := by
      simpa using (hasDerivAt_id p).const_sub a
    have hComp := hBase.comp_of_eq p hSub rfl
    have hGoal : HasDerivAt F (-(4 * exclCutoff (a - p) ^ 3 / (2 + 3 * exclCutoff (a - p) ^ 2)) * (-1)) p := hComp
    convert hGoal using 1
    dsimp only [dens]
    ring
  have hFTC := intervalIntegral.integral_eq_sub_of_hasDerivAt hDeriv
    (hCont.intervalIntegrable_of_Icc (sub_nonneg.mpr ha))
  rw [hFTC]
  simp only [F, sub_zero, sub_sub_cancel]

end F06FormalEconLab.Ch7
