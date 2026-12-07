import F06FormalEconLab.Ch2.VariationalDefs
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

namespace F06FormalEconLab.Ch2
open MeasureTheory

private theorem square_closed : IsClosed unitClosedSquare :=
  isClosed_Icc.prod isClosed_Icc

private theorem coordSum_continuous : Continuous coordSum :=
  continuous_fst.add continuous_snd

private theorem axis_mem_square {s : ℝ} (hs : s ∈ Set.Icc (0 : ℝ) 1) :
    (s, 0) ∈ unitClosedSquare ∧ (0, s) ∈ unitClosedSquare :=
  ⟨⟨hs, ⟨le_rfl, zero_le_one⟩⟩, ⟨⟨le_rfl, zero_le_one⟩, hs⟩⟩

private theorem kappa_strictAnti_pos : StrictAntiOn kappa (Set.Ioi 0) := by
  intro x hx y _ hxy
  have hx0 : 0 < x := hx
  have h := one_div_lt_one_div_of_lt (show 0 < 2 * x by positivity)
    (show 2 * x < 2 * y by linarith)
  unfold kappa
  linarith

private theorem kappa_nonneg_at_chord {s : ℝ} (hs : 0 < s)
    (hsub : s ≤ Real.sqrt (2 / 3)) : 0 ≤ kappa s := by
  have hr := Real.sq_sqrt (show (0 : ℝ) ≤ 2 / 3 by norm_num)
  have hs2 := mul_nonneg (sub_nonneg.mpr hsub)
    (show 0 ≤ Real.sqrt (2 / 3) + s by positivity)
  unfold kappa
  apply sub_nonneg.mpr
  apply (le_div_iff₀ (show 0 < 2 * s by positivity)).mpr
  nlinarith only [hr, hs2]

/-- Ch. 2 §2.4 Eq. (6) chord bracket: Hermite-Hadamard inequality along `[0, s]`. -/
theorem chord_hermite_hadamard_nonneg
    {φ : ℝ × ℝ → ℝ}
    (hConv : ConvexOn ℝ unitClosedSquare φ)
    (hCont : ContinuousOn φ unitClosedSquare)
    {s : ℝ} (hs0 : 0 < s) (hs1 : s ≤ 1) :
    0 ≤ φ (s, 0) + φ (0, s) - (2 / s) * ∫ x in (0 : ℝ)..s, φ (x, s - x) := by
  let A := φ (0, s)
  let B := φ (s, 0)
  let C := (B - A) / s
  have haxes := axis_mem_square ⟨hs0.le, hs1⟩
  have hline : Continuous (fun x : ℝ => (x, s - x)) :=
    continuous_id.prodMk (continuous_const.sub continuous_id)
  have hf : IntervalIntegrable (fun x => φ (x, s - x)) volume 0 s := by
    apply ContinuousOn.intervalIntegrable
    rw [Set.uIcc_of_le hs0.le]
    exact hCont.comp hline.continuousOn fun x hx =>
      ⟨⟨hx.1, hx.2.trans hs1⟩, ⟨sub_nonneg.mpr hx.2, by linarith [hx.1]⟩⟩
  have hlin : Continuous (fun x : ℝ => C * x) := continuous_const.mul continuous_id
  have hg := (continuous_const.add hlin : Continuous (fun x : ℝ => A + C * x))
  have hc : ∀ x ∈ Set.Icc (0 : ℝ) s, φ (x, s - x) ≤ A + C * x := by
    intro x hx
    have ht0 : 0 ≤ x / s := div_nonneg hx.1 hs0.le
    have ht1 : x / s ≤ 1 := (div_le_iff₀ hs0).mpr (by simpa using hx.2)
    have hm : (1 - x / s) • ((0, s) : ℝ × ℝ) + (x / s) • ((s, 0) : ℝ × ℝ) =
        (x, s - x) := by
      apply Prod.ext <;> simp [smul_eq_mul] <;> field_simp
    have hh := hConv.2 haxes.2 haxes.1 (sub_nonneg.mpr ht1) ht0
      (show 1 - x / s + x / s = 1 by ring)
    rw [hm] at hh
    change φ (x, s - x) ≤ (1 - x / s) * A + (x / s) * B at hh
    convert hh using 1
    dsimp [C]
    ring
  have hi := intervalIntegral.integral_mono_on hs0.le hf (hg.intervalIntegrable 0 s) hc
  have he : (∫ x in (0 : ℝ)..s, A + C * x) = (s / 2) * (A + B) := by
    rw [intervalIntegral.integral_add (continuous_const.intervalIntegrable 0 s)
      (hlin.intervalIntegrable 0 s), intervalIntegral.integral_const,
      intervalIntegral.integral_const_mul, integral_id]
    simp only [smul_eq_mul, sub_zero, zero_pow (by decide : (2 : ℕ) ≠ 0)]
    dsimp [C]
    field_simp
    ring
  change (∫ x in (0 : ℝ)..s, φ (x, s - x)) ≤ (∫ x in (0 : ℝ)..s, A + C * x) at hi
  rw [he] at hi
  have hh := mul_le_mul_of_nonneg_left hi (show 0 ≤ 2 / s by positivity)
  have hcancel : 2 / s * (s / 2 * (A + B)) = A + B := by field_simp
  rw [hcancel] at hh
  change 0 ≤ B + A - _
  linarith

/-- Exact vanishing of the Hermite-Hadamard chord bracket for any `coordSum`-invariant test `f (y₁ + y₂)`. -/
theorem chord_hermite_hadamard_eq_zero_of_coordSum
    (f : ℝ → ℝ) {s : ℝ} (hs : s ≠ 0) :
    f s + f s - (2 / s) * ∫ x in (0 : ℝ)..s, f (coordSum (x, s - x)) = 0 := by
  have h : (fun x : ℝ => f (coordSum (x, s - x))) = fun _ => f s := by
    funext x
    congr 1
    simp only [coordSum]
    ring
  rw [h, intervalIntegral.integral_const]
  simp only [smul_eq_mul, sub_zero]
  field_simp
  ring

/-- Ch. 2 §2.4 Eq. (6) variational inequality: `0 ≤ innerFirstVariation b S φ` on admissible convex tests
and exact vanishing at the inner profile `h_b(y₁ + y₂)`. -/
theorem innerFirstVariation_nonneg_and_zero_on_profile
    {b S : ℝ} (hb : 0 ≤ b) (hTb : exclCutoff b ≤ S) (hSub : S ≤ Real.sqrt (2 / 3)) :
    (∀ {φ : ℝ × ℝ → ℝ},
      ConvexOn ℝ unitClosedSquare φ →
      ContinuousOn φ unitClosedSquare →
      (∀ y ∈ unitClosedSquare, 0 ≤ φ y) →
      0 ≤ innerFirstVariation b S φ) ∧
    innerFirstVariation b S (fun y => innerProfile b (coordSum y)) = 0 := by
  have ht := (exclCutoff_spec_and_kappa_inv hb).1
  have hS1 : S ≤ 1 := hSub.trans (Real.sqrt_le_iff.mpr (by norm_num))
  have hcoef : ∀ s ∈ Set.Icc (exclCutoff b) S, 0 ≤ b - innerProfileDeriv b s := by
    intro s hs
    by_cases he : s ≤ exclCutoff b
    · simpa [innerProfileDeriv, he] using hb
    · rw [innerProfileDeriv, ite_eq_right he]
      have hk := kappa_nonneg_at_chord (ht.trans_le hs.1) (hs.2.trans hSub)
      unfold kappa at hk
      linarith
  have hmeas : MeasurableSet (swTriangle (exclCutoff b)) :=
    (square_closed.inter (isClosed_le coordSum_continuous continuous_const)).measurableSet
  constructor
  · intro φ hConv hCont hNonneg
    unfold innerFirstVariation
    refine add_nonneg (add_nonneg (mul_nonneg (by norm_num) ?_) (mul_nonneg hb ?_)) ?_
    · exact setIntegral_nonneg hmeas fun y hy => hNonneg y hy.1
    · apply intervalIntegral.integral_nonneg ht.le
      intro s hs
      have h := axis_mem_square ⟨hs.1, hs.2.trans (hTb.trans hS1)⟩
      exact add_nonneg (hNonneg _ h.1) (hNonneg _ h.2)
    · apply intervalIntegral.integral_nonneg hTb
      intro s hs
      exact mul_nonneg (hcoef s hs)
        (chord_hermite_hadamard_nonneg hConv hCont (ht.trans_le hs.1) (hs.2.trans hS1))
  · have harea : (∫ y in swTriangle (exclCutoff b), innerProfile b (coordSum y)) = 0 := by
      calc
        _ = ∫ _ in swTriangle (exclCutoff b), (0 : ℝ) :=
          setIntegral_congr_fun hmeas fun _ hy => ite_eq_left hy.2
        _ = 0 := by simp
    have hedge : (∫ s in (0 : ℝ)..exclCutoff b,
        innerProfile b (coordSum (s, 0)) + innerProfile b (coordSum (0, s))) = 0 := by
      calc
        _ = ∫ _ in (0 : ℝ)..exclCutoff b, (0 : ℝ) := by
          apply intervalIntegral.integral_congr
          intro s hs
          rw [Set.uIcc_of_le ht.le] at hs
          simp [coordSum, innerProfile, hs.2]
        _ = 0 := by simp
    have hchord : (∫ s in exclCutoff b..S, (b - innerProfileDeriv b s) *
        (innerProfile b (coordSum (s, 0)) + innerProfile b (coordSum (0, s)) -
          (2 / s) * (∫ x in (0 : ℝ)..s, innerProfile b (coordSum (x, s - x))))) = 0 := by
      calc
        _ = ∫ _ in exclCutoff b..S, (0 : ℝ) := by
          apply intervalIntegral.integral_congr
          intro s hs
          rw [Set.uIcc_of_le hTb] at hs
          have he := chord_hermite_hadamard_eq_zero_of_coordSum (innerProfile b)
            (ht.trans_le hs.1).ne'
          simp only [show coordSum (s, 0) = s by simp [coordSum],
            show coordSum (0, s) = s by simp [coordSum], he, mul_zero]
        _ = 0 := by simp
    simp only [innerFirstVariation, harea, hedge, hchord, mul_zero, add_zero]

set_option linter.unusedVariables false in
/-- Ch. 2 §2.4 Eq. (4) & endpoint bound: derives `p = a - κ(S)`, `κ(S) < a`, and `S ≤ √(2/3)`
directly from the MRZ Eq. (2) cut mass balance and `p ≤ a` (eliminating `hSWChordSlope`). -/
theorem slope_formula_and_cutoff_bounds_of_cutBalance
    {a S h p : ℝ} (hS0 : 0 < S) (hp0 : 0 < p)
    (hBalance : (S ^ 2 / 2) - ((2 * p - 2 * a - S) / Real.sqrt 2) * (Real.sqrt 2 * S) = 1)
    (hpLeA : p ≤ a) :
    p = a + (3 / 4) * S - 1 / (2 * S) ∧
    p = a - kappa S ∧
    kappa S < a ∧
    S ≤ Real.sqrt (2 / 3) := by
  have hr : Real.sqrt 2 ≠ 0 := by positivity
  have he : ((2 * p - 2 * a - S) / Real.sqrt 2) * (Real.sqrt 2 * S) =
      (2 * p - 2 * a - S) * S := by
    field_simp
  rw [he] at hBalance
  have hp : p = a + (3 / 4) * S - 1 / (2 * S) := by
    field_simp [hS0.ne']
    linarith only [hBalance]
  have hpk : p = a - kappa S := by
    rw [hp, kappa]
    ring
  refine ⟨hp, hpk, by linarith, Real.le_sqrt_of_sq_le ?_⟩
  nlinarith only [hBalance, mul_nonneg (sub_nonneg.mpr hpLeA) hS0.le]

/-- Ch. 2 §2.3 corner-triangle quadratic exclusion: `cornerQuadratic a c` is strictly midpoint-convex
on any nontrivial segment and cannot coincide up to a constant with an affine utility on `[x, y]`. -/
theorem corner_triangle_quadratic_exclusion
    (a : ℝ) (c : ℝ × ℝ) {x y : ℝ × ℝ} (hxy : x ≠ y)
    {v : ℝ × ℝ → ℝ} {k : ℝ}
    (hx : v x = cornerQuadratic a c x + k)
    (hy : v y = cornerQuadratic a c y + k)
    (hm : v ((1 / 2 : ℝ) • x + (1 / 2 : ℝ) • y) =
      cornerQuadratic a c ((1 / 2 : ℝ) • x + (1 / 2 : ℝ) • y) + k) :
    cornerQuadratic a c ((1 / 2 : ℝ) • x + (1 / 2 : ℝ) • y) <
      (1 / 2 : ℝ) * cornerQuadratic a c x + (1 / 2 : ℝ) * cornerQuadratic a c y ∧
    v ((1 / 2 : ℝ) • x + (1 / 2 : ℝ) • y) ≠ (1 / 2 : ℝ) * v x + (1 / 2 : ℝ) * v y := by
  have hdist : 0 < (x.1 - y.1)^2 + (x.2 - y.2)^2 := by
    by_contra! hn
    have hx' : x.1 = y.1 := by nlinarith [sq_nonneg (x.2 - y.2)]
    have hy' : x.2 = y.2 := by nlinarith [sq_nonneg (x.1 - y.1)]
    exact hxy (Prod.ext hx' hy')
  have he : (1 / 2 : ℝ) * cornerQuadratic a c x + (1 / 2 : ℝ) * cornerQuadratic a c y -
      cornerQuadratic a c ((1 / 2 : ℝ) • x + (1 / 2 : ℝ) • y) =
      (3 / 16) * ((x.1 - y.1)^2 + (x.2 - y.2)^2) := by
    simp only [cornerQuadratic, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
    ring
  have hlt : cornerQuadratic a c ((1 / 2 : ℝ) • x + (1 / 2 : ℝ) • y) <
      (1 / 2 : ℝ) * cornerQuadratic a c x + (1 / 2 : ℝ) * cornerQuadratic a c y := by
    linarith
  refine ⟨hlt, ?_⟩
  rw [hm, hx, hy]
  exact ne_of_lt (by linarith)

private theorem innerProfile_continuous (b : ℝ) : Continuous (innerProfile b) := by
  let t := exclCutoff b
  have ht : 0 < t := by
    change 0 < (Real.sqrt (4 * b ^ 2 + 6) - 2 * b) / 3
    have hr := Real.sq_sqrt (show 0 ≤ 4 * b ^ 2 + 6 by positivity)
    have hs := Real.sqrt_nonneg (4 * b ^ 2 + 6)
    by_contra! hn
    have h₁ : 0 ≤ 2 * b - Real.sqrt (4 * b ^ 2 + 6) := by linarith
    have h₂ : 0 ≤ 2 * b + Real.sqrt (4 * b ^ 2 + 6) := by linarith
    nlinarith only [hr, mul_nonneg h₁ h₂]
  let g := fun s : ℝ => b * (s - t) + (3 / 8) * (s ^ 2 - t ^ 2) -
    (1 / 2) * Real.log (s / t)
  have hg : ContinuousOn g (Set.Ici t) := by
    dsimp [g]
    exact ((continuous_const.mul (continuous_id.sub continuous_const)).add
      (continuous_const.mul ((continuous_id.pow 2).sub continuous_const))).continuousOn.sub
      (continuousOn_const.mul ((continuous_id.div_const t).continuousOn.log
        fun s hs => (div_pos (ht.trans_le hs) ht).ne'))
  have hl : ContinuousOn (innerProfile b) (Set.Iic t) :=
    continuousOn_const.congr fun _ hs => ite_eq_left hs
  have hu : ContinuousOn (innerProfile b) (Set.Ici t) := by
    apply hg.congr
    intro s hs
    rcases (show t ≤ s from hs).eq_or_lt with he | he
    · subst s
      simp [innerProfile, g, t, ht.ne']
    · exact ite_eq_right he.not_ge
  rw [← continuousOn_univ, ← Set.Iic_union_Ici]
  exact hl.union_of_isClosed hu isClosed_Iic isClosed_Ici

set_option linter.unusedVariables false in
/-- Continuity pasting across `coordSum y = S`: `continuationProfile a b S v_a` is continuous on `[0, 1]^2`. -/
theorem continuationProfile_continuousOn
    {a b S : ℝ} {v_a : ℝ × ℝ → ℝ}
    (hS0 : 0 < S)
    (hContA : ContinuousOn v_a unitClosedSquare)
    (hInnerA : ∀ y ∈ swTriangle S, v_a y = innerProfile a (coordSum y)) :
    ContinuousOn (continuationProfile a b S v_a) unitClosedSquare := by
  let L := unitClosedSquare ∩ {y | coordSum y ≤ S}
  let R := unitClosedSquare ∩ {y | S ≤ coordSum y}
  have hl : ContinuousOn (continuationProfile a b S v_a) L :=
    ((innerProfile_continuous b).comp coordSum_continuous).continuousOn.congr
      fun y hy => ite_eq_left hy.2
  have hr : ContinuousOn (continuationProfile a b S v_a) R := by
    have ho : ContinuousOn
        (fun y => v_a y + (b - a) * (coordSum y - S) + innerProfile b S - innerProfile a S) R :=
      ((((hContA.mono (show R ⊆ unitClosedSquare from fun _ hy => hy.1)).add
        (continuous_const.mul (coordSum_continuous.sub continuous_const)).continuousOn).add
        continuousOn_const).sub continuousOn_const)
    apply ho.congr
    intro y hy
    rcases (show S ≤ coordSum y from hy.2).eq_or_lt with he | he
    · have hv := hInnerA y ⟨hy.1, he.ge⟩
      simp only [continuationProfile, hv, ← he, ite_eq_left le_rfl]
      ring
    · exact ite_eq_right he.not_ge
  have he : L ∪ R = unitClosedSquare := by
    ext y
    exact ⟨fun h => h.elim And.left And.left, fun hy =>
      (le_total (coordSum y) S).elim (fun h => Or.inl ⟨hy, h⟩) (fun h => Or.inr ⟨hy, h⟩)⟩
  rw [← he]
  exact hl.union_of_isClosed hr
    (square_closed.inter (isClosed_le coordSum_continuous continuous_const))
    (square_closed.inter (isClosed_le continuous_const coordSum_continuous))

/-- Derives `hInnerEq` (inner-triangle uniqueness `v_a = h_a` + strict exterior gap)
from `Ch2PrimitiveModel` (eliminating `hInnerEq` as an assumption). -/
theorem inner_triangle_uniqueness_of_variational_split
    (M : Ch2PrimitiveModel) {a S : ℝ}
    (ha : 0 < a) (hc : HasPaidSWChordAt (M.v a) S) :
    S ≤ Real.sqrt (2 / 3) ∧
    kappa S < a ∧
    (∀ y ∈ swTriangle S, M.v a y = innerProfile a (coordSum y)) ∧
    (∀ y ∈ unitClosedSquare, S < coordSum y →
      innerProfile a S + innerProfileDeriv a S * (coordSum y - S) < M.v a y) := by
  have hc' := hc
  obtain ⟨hS, h, p, hp, _, hsupp, hcontact⟩ := hc'
  obtain ⟨hbal, hpa⟩ := M.hCutMassBalance a S ha hc h p hp hsupp hcontact
  obtain ⟨_, hpκ, hκ, hSub⟩ :=
    slope_formula_and_cutoff_bounds_of_cutBalance (h := h) hS.1 hp hbal hpa
  obtain ⟨ht, _, _, hkt⟩ := exclCutoff_spec_and_kappa_inv ha.le
  have hTa : exclCutoff a < S := by
    by_contra! hle
    have hk : kappa (exclCutoff a) ≤ kappa S :=
      kappa_strictAnti_pos.antitoneOn hS.1 ht hle
    rw [hkt] at hk
    exact hκ.not_ge hk
  obtain ⟨J, L, D, hD, hD', hJ, hJ', hL, hL', hself, hconst⟩ :=
    M.hInnerVariationalSplit a S ha hc hSub hTa
  obtain ⟨hvar, hzero⟩ := innerFirstVariation_nonneg_and_zero_on_profile ha.le hTa.le hSub
  have hv := hvar (M.hConv a ha) (M.hCont a ha) (M.hNonneg a ha)
  rw [hL, hL, hzero] at hJ
  rw [hself] at hJ'
  have hDz : D (M.v a) (fun y => innerProfile a (coordSum y)) = 0 := by linarith
  obtain ⟨c, hcEq, hcJ⟩ := hconst hDz
  have hcz : c = 0 := by linarith
  have hInner : ∀ y ∈ swTriangle S, M.v a y = innerProfile a (coordSum y) := by
    simpa only [hcz, add_zero] using hcEq
  refine ⟨hSub, hκ, hInner, ?_⟩
  have hAxis := (axis_mem_square ⟨hS.1.le, hS.2.le⟩).1
  have hSum : coordSum (S, 0) = S := add_zero S
  have hAt : (S, 0) ∈ affineContactSet (M.v a) h (p, p) := by
    rw [hcontact]
    exact ⟨hAxis, hSum⟩
  have hVal : innerProfile a S = h + p * S := by
    have he := hInner (S, 0) ⟨hAxis, hSum.le⟩
    rw [hSum] at he
    exact he.symm.trans (by simpa using hAt.2)
  have hDeriv : innerProfileDeriv a S = p := by
    rw [innerProfileDeriv, ite_eq_right hTa.not_ge, hpκ, kappa]
    ring
  intro y hy hyS
  have hlt : h + p * y.1 + p * y.2 < M.v a y := by
    refine lt_of_le_of_ne (hsupp y hy) fun he => ?_
    have hm : y ∈ affineContactSet (M.v a) h (p, p) := ⟨hy, he.symm⟩
    rw [hcontact] at hm
    exact hyS.ne hm.2.symm
  rw [hVal, hDeriv]
  convert hlt using 1
  unfold coordSum
  ring

/-- Ch. 2 §2.5 Eq. (7) exact continuation minimality: proves `V_b = continuationProfile a b S (M.v a)`
is convex, continuous, nonnegative on `[0, 1]^2`, minimizes `M.J b` over all nonnegative continuous convex
competitors, and therefore equals `M.v b` on `[0, 1]^2` (eliminating `hContinue` as an assumption). -/
theorem exact_continuation_minimality
    (M : Ch2PrimitiveModel) {a b S : ℝ}
    (ha : 0 < a) (hc : HasPaidSWChordAt (M.v a) S) (hkb : kappa S ≤ b) :
    let V_b := continuationProfile a b S (M.v a)
    ConvexOn ℝ unitClosedSquare V_b ∧
    ContinuousOn V_b unitClosedSquare ∧
    (∀ y ∈ unitClosedSquare, 0 ≤ V_b y) ∧
    (∀ φ : ℝ × ℝ → ℝ, ConvexOn ℝ unitClosedSquare φ → ContinuousOn φ unitClosedSquare →
      (∀ y ∈ unitClosedSquare, 0 ≤ φ y) → M.J b V_b ≤ M.J b φ) ∧
    (∀ y ∈ unitClosedSquare, M.v b y = V_b y) := by
  obtain ⟨hSub, hκ, hInner, hStrict⟩ := inner_triangle_uniqueness_of_variational_split M ha hc
  have hS := hc.1
  have hb := (kappa_nonneg_at_chord hS.1 hSub).trans hkb
  obtain ⟨hta, _, _, hka⟩ := exclCutoff_spec_and_kappa_inv ha.le
  obtain ⟨htb, _, _, hkt⟩ := exclCutoff_spec_and_kappa_inv hb
  have hTa : exclCutoff a < S := by
    by_contra! hle
    exact hκ.not_ge (hka ▸ kappa_strictAnti_pos.antitoneOn hS.1 hta hle)
  have hTb : exclCutoff b ≤ S := by
    by_contra! hlt
    exact hkb.not_gt (hkt ▸ kappa_strictAnti_pos hS.1 htb hlt)
  obtain ⟨hConv, hNonneg, _, _⟩ := continuationProfile_convex_nonneg_and_zeroSet
    ha.le hb hS.1 hS.2 hSub hTa hTb (M.hConv a ha) hInner hStrict
  have hCont := continuationProfile_continuousOn (b := b) hS.1 (M.hCont a ha) hInner
  obtain ⟨L, D, hsplit, hL, hLV, hLa, hLshift⟩ :=
    M.hContinuationVariationalSplit a b S ha hc hSub hκ hkb
  obtain ⟨hvar, hzero⟩ := innerFirstVariation_nonneg_and_zero_on_profile hb hTb hSub
  intro V_b
  have hmin : ∀ φ, ConvexOn ℝ unitClosedSquare φ → ContinuousOn φ unitClosedSquare →
      (∀ y ∈ unitClosedSquare, 0 ≤ φ y) → M.J b V_b ≤ M.J b φ := by
    intro φ hC hCt hN
    obtain ⟨hD, hJ⟩ := hsplit φ hC hCt hN
    rw [hzero, hLV, hLa, hLshift] at hJ
    change M.J b (continuationProfile a b S (M.v a)) ≤ M.J b φ
    linarith [hvar hC hCt hN, hL φ hC hCt]
  exact ⟨hConv, hCont, hNonneg, hmin, M.hMinimizerUnique b hb V_b hConv hCont hNonneg hmin⟩

/-- Main Ch. 2 Unique Critical Threshold Theorem derived directly from the reduced `Ch2PrimitiveModel`
(no `hContinue`, `hInnerEq`, or `hSWChordSlope` assumptions). -/
theorem unique_critical_threshold_of_primitive (M : Ch2PrimitiveModel) :
    let SStar := sSup (paidSWChordSums M.v)
    let aStar := kappa SStar
    0 < SStar ∧ SStar < Real.sqrt (2 / 3) ∧
    (2949 / 100000 : ℝ) < aStar ∧ aStar < 2 ∧
    paidChordParams M.v = Set.Ioi aStar ∧
    (∀ a' : ℝ, paidChordParams M.v = Set.Ioi a' → a' = aStar) ∧
    (∀ a ∈ Set.Ioc (0 : ℝ) aStar, ¬ HasPaidTwoEndedChord (M.v a)) ∧
    {y ∈ unitClosedSquare | M.v aStar y = 0} = swTriangle SStar := by
  let M_full : Ch2VariationalModel :=
    { v := M.v
      hConv := M.hConv
      hCont := M.hCont
      hNoPaid2DFace := M.hNoPaid2DFace
      hClassify := M.hClassify
      hSWChordSlope := fun _ _ ha hc =>
        let h := inner_triangle_uniqueness_of_variational_split M ha hc
        ⟨h.1, h.2.1⟩
      hInnerEq := fun _ _ ha hc _ =>
        (inner_triangle_uniqueness_of_variational_split M ha hc).2.2
      hContinue := fun _ _ _ ha hc _ hkb => (exact_continuation_minimality M ha hc hkb).2.2.2.2
      hLargeParam := M.hLargeParam
      hSmallBarrier := M.hSmallBarrier }
  obtain ⟨h₁, h₂, h₃, h₄, h₅, h₆, h₇⟩ := unique_critical_threshold M_full
  exact ⟨h₁, h₂, h₃, h₄, h₅, h₆, h₇, critical_zeroSet_eq_swTriangle M_full⟩

end F06FormalEconLab.Ch2
