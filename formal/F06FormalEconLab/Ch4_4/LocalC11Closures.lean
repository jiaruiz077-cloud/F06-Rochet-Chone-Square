import F06FormalEconLab.Ch4_4.LocalC11Core
import F06FormalEconLab.Ch2.RochetChoneVariational
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

namespace F06FormalEconLab.Ch4_4
open MeasureTheory
open F06FormalEconLab.Ch2

/-- Positive-measure theorem for open affine-lift section `S = {y ∈ D | f y < ℓ y}` under
`ContinuousOn` on open domain `D` (`0 < ℓ (0, 0) - f (0, 0)`). -/
theorem affineLift_open_section_pos_measure
    {D : Set (ℝ × ℝ)} {ℓ f : ℝ × ℝ → ℝ}
    (hDopen : IsOpen D)
    (h0D : (0, 0) ∈ D)
    (hℓCont : Continuous ℓ)
    (hfCont : ContinuousOn f D)
    (hLift0 : 0 < ℓ (0, 0) - f (0, 0)) :
    let S := {y : ℝ × ℝ | y ∈ D ∧ f y < ℓ y}
    IsOpen S ∧ (0, 0) ∈ S ∧ 0 < volume S := by
  intro S
  have hSopen : IsOpen S := by
    rw [Metric.isOpen_iff]
    intro y hy
    obtain ⟨δD, hδDpos, hδD⟩ := Metric.isOpen_iff.mp hDopen y hy.1
    have hDiffCont : ContinuousOn (fun z => ℓ z - f z) D := hℓCont.continuousOn.sub hfCont
    have hε : 0 < (ℓ y - f y) / 2 := half_pos (sub_pos.mpr hy.2)
    obtain ⟨δC, hδCpos, hδC⟩ := Metric.continuousOn_iff.mp hDiffCont y hy.1 _ hε
    refine ⟨min δD δC, lt_min hδDpos hδCpos, fun z hz => ?_⟩
    have hzD : z ∈ D := hδD (Metric.mem_ball.mpr ((Metric.mem_ball.mp hz).trans_le (min_le_left _ _)))
    have hdist : dist (ℓ z - f z) (ℓ y - f y) < (ℓ y - f y) / 2 :=
      hδC z hzD ((Metric.mem_ball.mp hz).trans_le (min_le_right _ _))
    rw [Real.dist_eq, abs_lt] at hdist
    exact ⟨hzD, sub_pos.mp (by linarith [hdist.1])⟩
  have h0S : (0, 0) ∈ S := ⟨h0D, sub_pos.mp hLift0⟩
  exact ⟨hSopen, h0S, hSopen.measure_pos volume ⟨(0, 0), h0S⟩⟩

/-- Combined continuity-grounded `Ch. 4.4` quadratic error bound without needing `0 < sVol`
as an unproved external premise: if `D` is open and has finite measure (`volume D < ⊤`),
then `0 < (volume S).toReal` holds automatically and feeds into `affineLift_quadratic_error_bound`. -/
theorem affineLift_quadratic_error_bound_of_continuous
    {D : Set (ℝ × ℝ)} {ℓ f : ℝ × ℝ → ℝ}
    {h r d M perimE E : ℝ}
    (hDopen : IsOpen D)
    (hDfin : volume D < ⊤)
    (h0D : (0, 0) ∈ D)
    (hℓCont : Continuous ℓ)
    (hfCont : ContinuousOn f D)
    (hLift0 : 0 < ℓ (0, 0) - f (0, 0))
    (hh : 0 < h) (hr : 0 < r) (hd : 0 < d) (hM : 0 ≤ M)
    (hp : 0 ≤ perimE)
    (h44A : E ≤ (3 * h * (volume {y : ℝ × ℝ | y ∈ D ∧ f y < ℓ y}).toReal + M * h * perimE) * 2)
    (hStar : d * perimE ≤ 2 * (volume {y : ℝ × ℝ | y ∈ D ∧ f y < ℓ y}).toReal)
    (h44B : (volume {y : ℝ × ℝ | y ∈ D ∧ f y < ℓ y}).toReal * h ^ 2 ≤ 128 * r ^ 2 * E) :
    let sVol := (volume {y : ℝ × ℝ | y ∈ D ∧ f y < ℓ y}).toReal
    0 < sVol ∧ h ≤ 256 * (3 + 2 * M / d) * r ^ 2 := by
  let S := {y : ℝ × ℝ | y ∈ D ∧ f y < ℓ y}
  obtain ⟨_, _, hPos⟩ := affineLift_open_section_pos_measure hDopen h0D hℓCont hfCont hLift0
  have hSfin : volume S ≠ ⊤ := ne_top_of_le_ne_top hDfin.ne (measure_mono (fun _ hy => hy.1))
  have hsVol : 0 < (volume S).toReal := ENNReal.toReal_pos hPos.ne' hSfin
  have h44B_div : h ^ 2 * (volume S).toReal / (128 * r ^ 2) ≤ E :=
    (div_le_iff₀ (by positivity : (0 : ℝ) < 128 * r ^ 2)).mpr (by nlinarith [h44B])
  have hBound := affineLift_quadratic_error_bound hh hr hd hM hsVol hp h44A hStar h44B_div
  refine ⟨hsVol, hBound.trans_eq (by ring)⟩

/-- Independent east-edge normal derivative theorem (closes `iss-bbc2913909a3`: does NOT require
simultaneous differentiability on the north edge `(t₁, 0)`). -/
theorem evenReflected_east_upper_normal_deriv
    {U v : ℝ × ℝ → ℝ} {A t₂ : ℝ}
    (hRel : ∀ y ∈ quadrant, U y = v (1 - y.1, 1 - y.2) + A * (y.1 + y.2))
    (hDiff₁ : DifferentiableAt ℝ (evenReflect U) (0, t₂))
    (ht₂ : t₂ ∈ Set.Icc (0 : ℝ) 1) :
    fderiv ℝ (evenReflect U) (0, t₂) (1, 0) = 0 ∧
    HasDerivWithinAt (fun y₁ : ℝ => v (y₁, 1 - t₂)) A (Set.Icc (0 : ℝ) 1) 1 := by
  have even_zero {f : ℝ → ℝ} {d : ℝ} (hf : HasDerivAt f d 0)
      (he : ∀ s, f (-s) = f s) : d = 0 := by
    have hn := hf.comp_of_eq 0 (hasDerivAt_id' (0 : ℝ)).neg (by simp)
    have hn' : HasDerivAt f (-d) 0 := by
      simpa only [mul_neg, mul_one, Function.comp_def, Pi.neg_apply, he] using hn
    linarith [hf.unique hn']
  have h₁ : HasDerivAt (fun s => evenReflect U (s, t₂))
      (fderiv ℝ (evenReflect U) (0, t₂) (1, 0)) 0 :=
    hDiff₁.hasFDerivAt.comp_hasDerivAt_of_eq 0
      ((hasDerivAt_id' (0 : ℝ)).prodMk (hasDerivAt_const 0 t₂)) rfl
  have hz₁ := even_zero h₁ (fun s => evenReflect_neg_fst U (s, t₂))
  rw [hz₁] at h₁
  have harg : HasDerivAt (fun y : ℝ => 1 - y) (-1) 1 := by
    simpa using (hasDerivAt_id (1 : ℝ)).const_sub 1
  have hc := h₁.comp_of_eq 1 harg (sub_self (1 : ℝ)).symm
  have ha := (harg.add_const t₂).const_mul A
  have hb : HasDerivAt (fun y => evenReflect U (1 - y, t₂) - A * (1 - y + t₂)) A 1 := by
    change HasDerivAt (((fun s => evenReflect U (s, t₂)) ∘ fun y => 1 - y) - fun y => A * (1 - y + t₂)) A 1
    convert hc.sub ha using 1
    ring
  refine ⟨hz₁, hb.hasDerivWithinAt.congr ?_ ?_⟩
  · intro y hy
    have hy' : 1 - y ∈ Set.Icc (0 : ℝ) 1 := ⟨by linarith [hy.2], by linarith [hy.1]⟩
    have he := hRel (1 - y, t₂) ⟨hy', ht₂⟩
    simp only [evenReflect, absReflect, abs_of_nonneg hy'.1, abs_of_nonneg ht₂.1]
    dsimp only at he
    rw [show 1 - (1 - y) = y by ring] at he
    linarith
  · have hy' : (0 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := ⟨le_rfl, zero_le_one⟩
    have he := hRel (0, t₂) ⟨hy', ht₂⟩
    simp only [evenReflect, absReflect, abs_zero, abs_of_nonneg ht₂.1, sub_self, sub_zero] at he ⊢
    linarith

/-- Independent north-edge normal derivative theorem (closes `iss-bbc2913909a3`). -/
theorem evenReflected_north_upper_normal_deriv
    {U v : ℝ × ℝ → ℝ} {A t₁ : ℝ}
    (hRel : ∀ y ∈ quadrant, U y = v (1 - y.1, 1 - y.2) + A * (y.1 + y.2))
    (hDiff₂ : DifferentiableAt ℝ (evenReflect U) (t₁, 0))
    (ht₁ : t₁ ∈ Set.Icc (0 : ℝ) 1) :
    fderiv ℝ (evenReflect U) (t₁, 0) (0, 1) = 0 ∧
    HasDerivWithinAt (fun y₂ : ℝ => v (1 - t₁, y₂)) A (Set.Icc (0 : ℝ) 1) 1 := by
  have even_zero {f : ℝ → ℝ} {d : ℝ} (hf : HasDerivAt f d 0)
      (he : ∀ s, f (-s) = f s) : d = 0 := by
    have hn := hf.comp_of_eq 0 (hasDerivAt_id' (0 : ℝ)).neg (by simp)
    have hn' : HasDerivAt f (-d) 0 := by
      simpa only [mul_neg, mul_one, Function.comp_def, Pi.neg_apply, he] using hn
    linarith [hf.unique hn']
  have h₂ : HasDerivAt (fun s => evenReflect U (t₁, s))
      (fderiv ℝ (evenReflect U) (t₁, 0) (0, 1)) 0 :=
    hDiff₂.hasFDerivAt.comp_hasDerivAt_of_eq 0
      ((hasDerivAt_const 0 t₁).prodMk (hasDerivAt_id' (0 : ℝ))) rfl
  have hz₂ := even_zero h₂ (fun s => evenReflect_neg_snd U (t₁, s))
  rw [hz₂] at h₂
  have harg : HasDerivAt (fun y : ℝ => 1 - y) (-1) 1 := by
    simpa using (hasDerivAt_id (1 : ℝ)).const_sub 1
  have hc := h₂.comp_of_eq 1 harg (sub_self (1 : ℝ)).symm
  have ha := (harg.add_const t₁).const_mul A
  have hb : HasDerivAt (fun y => evenReflect U (t₁, 1 - y) - A * (1 - y + t₁)) A 1 := by
    change HasDerivAt (((fun s => evenReflect U (t₁, s)) ∘ fun y => 1 - y) - fun y => A * (1 - y + t₁)) A 1
    convert hc.sub ha using 1
    ring
  refine ⟨hz₂, hb.hasDerivWithinAt.congr ?_ ?_⟩
  · intro y hy
    have hy' : 1 - y ∈ Set.Icc (0 : ℝ) 1 := ⟨by linarith [hy.2], by linarith [hy.1]⟩
    have he := hRel (t₁, 1 - y) ⟨ht₁, hy'⟩
    simp only [evenReflect, absReflect, abs_of_nonneg hy'.1, abs_of_nonneg ht₁.1]
    dsimp only at he
    rw [show 1 - (1 - y) = y by ring] at he
    nlinarith only [he]
  · have hy' : (0 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := ⟨le_rfl, zero_le_one⟩
    have he := hRel (t₁, 0) ⟨ht₁, hy'⟩
    simp only [evenReflect, absReflect, abs_zero, abs_of_nonneg ht₁.1, sub_self, sub_zero] at he ⊢
    nlinarith only [he]

/-- Concrete `Ch2OriginalModel` grounding for Ch. 4.4 reflected potential
`U(y) = M.v a (1 - y.1, 1 - y.2) + (a + 1) * (y.1 + y.2)`. -/
theorem ch2_rochet_chone_evenReflect_convex_and_obstacle
    (M : Ch2OriginalModel) {a : ℝ} (ha : 0 < a)
    (hUpperSlope : ∀ x y : ℝ × ℝ, x ∈ unitClosedSquare → y ∈ unitClosedSquare →
      x.1 ≤ y.1 → x.2 ≤ y.2 → M.v a y - M.v a x ≤ (a + 1) * ((y.1 - x.1) + (y.2 - x.2))) :
    let A := a + 1
    let U : ℝ × ℝ → ℝ := fun y => M.v a (1 - y.1, 1 - y.2) + A * (y.1 + y.2)
    ConvexOn ℝ quadrant U ∧
    (∀ ⦃x y : ℝ × ℝ⦄, x ∈ quadrant → y ∈ quadrant → x.1 ≤ y.1 → x.2 ≤ y.2 → U x ≤ U y) ∧
    (∀ y ∈ quadrant, A * (y.1 + y.2) ≤ U y) ∧
    ConvexOn ℝ reflectedSquare (evenReflect U) ∧
    (∀ x ∈ reflectedSquare, A * (|x.1| + |x.2|) ≤ evenReflect U x) := by
  intro A U
  have hQconv : Convex ℝ quadrant := (convex_Icc 0 1).prod (convex_Icc 0 1)
  have hMap : ∀ y ∈ quadrant, (1 - y.1, 1 - y.2) ∈ unitClosedSquare := by
    intro y hy
    exact ⟨⟨by linarith [hy.1.2], by linarith [hy.1.1]⟩,
      ⟨by linarith [hy.2.2], by linarith [hy.2.1]⟩⟩
  have hUconv : ConvexOn ℝ quadrant U := by
    refine ⟨hQconv, fun x hx y hy c₁ c₂ hc₁ hc₂ hsum => ?_⟩
    have hcomb : (1 - (c₁ • x + c₂ • y).1, 1 - (c₁ • x + c₂ • y).2) =
        c₁ • (1 - x.1, 1 - x.2) + c₂ • (1 - y.1, 1 - y.2) := by
      apply Prod.ext
      · simp only [smul_eq_mul, Prod.fst_add, Prod.smul_fst]
        nlinarith [hsum]
      · simp only [smul_eq_mul, Prod.snd_add, Prod.smul_snd]
        nlinarith [hsum]
    have hv := (M.hConv a ha).2 (hMap x hx) (hMap y hy) hc₁ hc₂ hsum
    dsimp only [U]
    rw [hcomb]
    simp only [smul_eq_mul, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd] at hv ⊢
    nlinarith only [hv, hsum]
  have hUmono : ∀ ⦃x y : ℝ × ℝ⦄, x ∈ quadrant → y ∈ quadrant → x.1 ≤ y.1 → x.2 ≤ y.2 → U x ≤ U y := by
    intro x y hx hy hx₁ hx₂
    have hxy := hUpperSlope (1 - y.1, 1 - y.2) (1 - x.1, 1 - x.2)
      (hMap y hy) (hMap x hx) (by linarith) (by linarith)
    dsimp only [U, A]
    linarith
  have hUobs : ∀ y ∈ quadrant, A * (y.1 + y.2) ≤ U y := by
    intro y hy
    have hn := M.hNonneg a ha (1 - y.1, 1 - y.2) (hMap y hy)
    dsimp only [U]
    linarith
  exact ⟨hUconv, hUmono, hUobs, evenReflect_convex hUconv hUmono, evenReflect_aboveObstacle hUobs⟩

end F06FormalEconLab.Ch4_4
