import F06FormalEconLab.Ch3.ProjectionCertDefs

import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.Calculus.Deriv.MeanValue

namespace F06FormalEconLab.Ch3
open MeasureTheory
open scoped BigOperators

private theorem paired_score_identity
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] (f g z q : E) :
    pairedCertScore f g z =
      2 * inner ℝ (f - q) (g - q) + 2 * inner ℝ q z -
        (1 / 2) * ‖z - (f + g - (2 : ℝ) • q)‖ ^ 2 := by
  simp only [pairedCertScore, ← real_inner_self_eq_norm_sq, inner_sub_left, inner_sub_right,
    inner_add_left, inner_add_right, real_inner_smul_right, real_inner_comm]
  ring

private theorem midpoint_norm_sq
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] (f g z q : E) :
    ‖z - (f + g - (2 : ℝ) • q)‖ ^ 2 =
      4 * ‖q - (1 / 2 : ℝ) • (f + g - z)‖ ^ 2 := by
  simp only [← real_inner_self_eq_norm_sq, inner_sub_left, inner_sub_right,
    inner_add_left, inner_add_right, real_inner_smul_right, real_inner_comm]
  ring

/-- 1. Ch. 3 §§3.2–3.3: `ch3FieldF` properties: exact area weight integral `A(s)`, piecewise
divergence `3`, tangential seam flux balance at `s = 1`, zero cut normal flux on `s = b`, reference cut
`exclCutoff 5 < 1/8 < exclCutoff 3`, and `H'(s) = ch3BandSlope s = -κ(s)`. -/
theorem ch3FieldF_properties_and_cutFlux :
    (∀ s ∈ Set.Ioo (0 : ℝ) 2, (∫ t in s..2, ch3ChordLength t) = ch3AreaWeight s) ∧
    (∀ y ∈ F06FormalEconLab.Ch2.unitOpenSquare, y.1 + y.2 < 1 →
      ∃ d₁ d₂ : ℝ, HasDerivAt (fun x => (ch3FieldF (x, y.2)).1) d₁ y.1 ∧
        HasDerivAt (fun x => (ch3FieldF (y.1, x)).2) d₂ y.2 ∧ d₁ + d₂ = 3) ∧
    (∀ y ∈ F06FormalEconLab.Ch2.unitOpenSquare, 1 < y.1 + y.2 →
      ∃ d₁ d₂ : ℝ, HasDerivAt (fun x => (ch3FieldF (x, y.2)).1) d₁ y.1 ∧
        HasDerivAt (fun x => (ch3FieldF (y.1, x)).2) d₂ y.2 ∧ d₁ + d₂ = 3) ∧
    (∀ y : ℝ × ℝ, y.1 + y.2 = 1 →
      ((3 * y.1 - 1) / 2 - (3 / 2 - 1 / (y.1 + y.2) ^ 2) * y.1) +
      ((3 * y.2 - 1) / 2 - (3 / 2 - 1 / (y.1 + y.2) ^ 2) * y.2) = 0) ∧
    (∀ b : ℝ, 0 < b → b < 1 → ∀ y : ℝ × ℝ, y.1 + y.2 = b →
      (ch3ShiftedField b y).1 + (ch3ShiftedField b y).2 = 0) ∧
    F06FormalEconLab.Ch2.exclCutoff 5 < 1 / 8 ∧
    1 / 8 < F06FormalEconLab.Ch2.exclCutoff 3 ∧
    ∀ s : ℝ, 0 < s →
      HasDerivAt ch3BandPotential (ch3BandSlope s) s ∧
      ch3BandSlope s = -F06FormalEconLab.Ch2.kappa s := by
  have hi (a b : ℝ) : IntervalIntegrable (fun t : ℝ => t) volume a b :=
    continuous_id.intervalIntegrable _ _
  have hj (a b : ℝ) : IntervalIntegrable (fun t : ℝ => 2 - t) volume a b :=
    (continuous_const.sub continuous_id).intervalIntegrable _ _
  have hlinear (a b : ℝ) : (∫ t in a..b, t) = (b ^ 2 - a ^ 2) / 2 := by
    exact integral_id
  have htail (a : ℝ) (ha : 1 ≤ a) (ha₂ : a ≤ 2) :
      (∫ t in a..2, ch3ChordLength t) = (2 - a) ^ 2 / 2 := by
    calc
      (∫ t in a..2, ch3ChordLength t) = (∫ t in a..2, 2 - t) := by
        apply intervalIntegral.integral_congr
        rw [Set.uIcc_of_le ha₂]
        intro t ht
        exact ite_eq_right (not_lt.mpr (ha.trans ht.1))
      _ = _ := by
        rw [intervalIntegral.integral_sub intervalIntegrable_const (hi _ _),
          intervalIntegral.integral_const, hlinear]
        simp [smul_eq_mul]
        ring
  have hlower (a : ℝ) (ha : a ≤ 1) :
      Set.EqOn ch3ChordLength id (Set.uIcc a 1) := by
    rw [Set.uIcc_of_le ha]
    intro t ht
    by_cases h : t < 1
    · simp [ch3ChordLength, h]
    · have ht₁ : t = 1 := le_antisymm ht.2 (le_of_not_gt h)
      norm_num [ht₁, ch3ChordLength]
  have hupper (a : ℝ) (ha : 1 ≤ a) (ha₂ : a ≤ 2) :
      Set.EqOn ch3ChordLength (fun t => 2 - t) (Set.uIcc a 2) := by
    rw [Set.uIcc_of_le ha₂]
    intro t ht
    exact ite_eq_right (not_lt.mpr (ha.trans ht.1))
  have hfield (x c : ℝ) (h : x + c ≠ 0) :
      HasDerivAt (fun t => (3 / 2 - 1 / (t + c) ^ 2) * t)
        (3 / 2 - 1 / (x + c) ^ 2 + 2 * x / (x + c) ^ 3) x := by
    have hs := ((hasDerivAt_id x).add_const c).pow 2
    have hd := (hasDerivAt_const x (1 : ℝ)).div hs (pow_ne_zero 2 h)
    convert ((hasDerivAt_const x (3 / 2 : ℝ)).sub hd).mul (hasDerivAt_id x) using 1
    · rfl
    · simp [id, Pi.pow_apply, Pi.div_apply, Pi.sub_apply]
      field_simp [h]
      ring
  have hbelow (x c : ℝ) (hx : 0 < x + c) (h : x + c < 1) :
      HasDerivAt (fun t => (ch3FieldF (t, c)).1)
        (3 / 2 - 1 / (x + c) ^ 2 + 2 * x / (x + c) ^ 3) x := by
    apply (hfield x c hx.ne').congr_of_eventuallyEq
    have ho : IsOpen {t : ℝ | t + c < 1} :=
      isOpen_lt (continuous_id.add continuous_const) continuous_const
    filter_upwards [ho.mem_nhds h] with t ht
    exact congrArg Prod.fst (ite_eq_left ht)
  have habove (x c : ℝ) (h : 1 < x + c) :
      HasDerivAt (fun t => (ch3FieldF (t, c)).1) (3 / 2) x := by
    have hd : HasDerivAt (fun t : ℝ => (3 * t - 1) / 2) (3 / 2) x := by
      convert (((hasDerivAt_id x).const_mul 3).sub_const 1).div_const 2 using 1
      <;> simp [id]
    apply hd.congr_of_eventuallyEq
    have ho : IsOpen {t : ℝ | 1 < t + c} :=
      isOpen_lt continuous_const (continuous_id.add continuous_const)
    filter_upwards [ho.mem_nhds h] with t ht
    exact congrArg Prod.fst (ite_eq_right (not_lt.mpr (show 1 < t + c from ht).le))
  have hswap (x y : ℝ) : (ch3FieldF (x, y)).2 = (ch3FieldF (y, x)).1 := by
    unfold ch3FieldF
    simp only [add_comm x y]
    split <;> rfl
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro s hs
    by_cases h : s < 1
    · have hi₁ := (hi s 1).congr ((hlower s h.le).symm.mono Set.uIoc_subset_uIcc)
      have hi₂ := (hj 1 2).congr
        ((hupper 1 le_rfl (by norm_num)).symm.mono Set.uIoc_subset_uIcc)
      have hfirst : (∫ t in s..1, ch3ChordLength t) = (∫ t in s..1, t) :=
        intervalIntegral.integral_congr (hlower s h.le)
      rw [← intervalIntegral.integral_add_adjacent_intervals hi₁ hi₂, hfirst, hlinear,
        htail 1 le_rfl (by norm_num), ch3AreaWeight, ite_eq_left h]
      ring
    · rw [htail s (le_of_not_gt h) hs.2.le, ch3AreaWeight, ite_eq_right h]
  · intro y hy h
    have hy₁ : 0 < y.1 := hy.1.1
    have hy₂ : 0 < y.2 := hy.2.1
    have hp : 0 < y.1 + y.2 := add_pos hy₁ hy₂
    have h₂ : HasDerivAt (fun t => (ch3FieldF (y.1, t)).2)
        (3 / 2 - 1 / (y.2 + y.1) ^ 2 + 2 * y.2 / (y.2 + y.1) ^ 3) y.2 := by
      simpa only [hswap y.1] using hbelow y.2 y.1 (by linarith) (by linarith)
    refine ⟨_, _, hbelow _ _ hp h, h₂, ?_⟩
    rw [add_comm y.2 y.1]
    field_simp [hp.ne']
    ring
  · intro y _ h
    refine ⟨3 / 2, 3 / 2, habove _ _ h, ?_, by norm_num⟩
    simpa only [hswap y.1] using habove y.2 y.1 (by linarith)
  · intro y hy
    rw [hy]
    linarith [hy]
  · intro b hb hb₁ y hy
    simp only [ch3ShiftedField, ch3FieldF, hy, ite_eq_left hb₁, ch3BandSlope]
    calc
      _ = (3 / 2 - 1 / b ^ 2) * (y.1 + y.2) - 2 * (3 * b / 4 - 1 / (2 * b)) := by ring
      _ = 0 := by rw [hy]; field_simp [hb.ne']; ring
  · obtain ⟨ht, _, hq, _⟩ := F06FormalEconLab.Ch2.exclCutoff_spec_and_kappa_inv
      (a := 5) (by norm_num)
    by_contra! h
    nlinarith [mul_nonneg (sub_nonneg.mpr h)
      (add_nonneg ht.le (show (0 : ℝ) ≤ 1 / 8 by norm_num))]
  · obtain ⟨ht, _, hq, _⟩ := F06FormalEconLab.Ch2.exclCutoff_spec_and_kappa_inv
      (a := 3) (by norm_num)
    by_contra! h
    nlinarith [mul_nonneg (sub_nonneg.mpr h)
      (add_nonneg ht.le (show (0 : ℝ) ≤ 1 / 8 by norm_num))]
  · intro s hs
    constructor
    · convert ((((hasDerivAt_id s).pow 2).const_mul 3).div_const 8).sub
        ((Real.hasDerivAt_log hs.ne').const_mul (1 / 2)) using 1
      · rfl
      · simp [ch3BandSlope, id]
        field_simp [hs.ne']
        ring
    · unfold ch3BandSlope F06FormalEconLab.Ch2.kappa
      ring

private theorem moreau_midpoint_counterexample :
    IsConvexCone (Set.Ici (0 : ℝ)) ∧
    IsConeProjection (Set.Ici (0 : ℝ)) (0 : ℝ) 0 ∧
    (1 : ℝ) ∈ Set.Ici (0 : ℝ) ∧
    (-1 : ℝ) ∈ polarCone (Set.Ici (0 : ℝ)) ∧
    moreauGapSq (0 : ℝ) 1 (-1) / 4 <
      ‖(0 : ℝ) - (1 / 2 : ℝ) • ((0 : ℝ) + 1 - (-1))‖ ^ 2 := by
  refine ⟨⟨convex_Ici 0, ?_⟩, ⟨Set.mem_Ici.mpr le_rfl, ?_⟩, Set.mem_Ici.mpr zero_le_one, ?_, ?_⟩
  · intro x hx t ht
    exact Set.mem_Ici.mpr (mul_nonneg ht (Set.mem_Ici.mp hx))
  · intro q _
    simp
  · intro q hq
    simpa [Real.inner_apply] using (neg_nonpos.mpr (Set.mem_Ici.mp hq))
  · norm_num [moreauGapSq, Real.inner_apply, Real.norm_eq_abs, smul_eq_mul]

/-- 2. Ch. 3 Eq. (10): Moreau convex-cone projection orthogonality and continuum `L²` primal-dual gap bound. -/
theorem coneProjection_orthogonality_and_moreau_gap
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {K : Set E} {f p g ξ : E}
    (hCone : IsConvexCone K) (hProj : IsConeProjection K f p)
    (hg : g ∈ K) (hξ : ξ ∈ polarCone K) :
    inner ℝ (f - p) p = 0 ∧
    (f - p) ∈ polarCone K ∧
    moreauGapSq f g ξ = ‖g - f‖ ^ 2 - 2 * inner ℝ f ξ + ‖ξ‖ ^ 2 ∧
    ‖g - p‖ ^ 2 ≤ moreauGapSq f g ξ ∧
    ‖p - (1 / 2 : ℝ) • (f + g - ξ)‖ ^ 2 ≤ (moreauGapSq f g ξ - 2 * inner ℝ g ξ) / 4 ∧
    ‖p - (1 / 2 : ℝ) • (f + g - ξ)‖ ^ 2 ≤ moreauGapSq f g ξ / 2 := by
  have hp := hProj.1
  have h₀ : (0 : E) ∈ K := by simpa using hCone.2 hp (show (0 : ℝ) ≤ 0 from le_rfl)
  have h₂ := hCone.2 hp (show (0 : ℝ) ≤ 2 by norm_num)
  have hn := hProj.2 0 h₀
  have ht := hProj.2 ((2 : ℝ) • p) h₂
  have horth : inner ℝ (f - p) p = 0 := by
    simp only [zero_sub, inner_neg_right] at hn
    simp only [inner_sub_right, real_inner_smul_right] at ht
    linarith
  have hpolar : f - p ∈ polarCone K := by
    intro x hx
    have hadd : p + x ∈ K := by
      have hmid := hCone.1 hp hx (show (0 : ℝ) ≤ 1 / 2 by norm_num)
        (show (0 : ℝ) ≤ 1 / 2 by norm_num) (by norm_num : (1 / 2 : ℝ) + 1 / 2 = 1)
      have htwice := hCone.2 hmid (show (0 : ℝ) ≤ 2 by norm_num)
      simpa [smul_add, smul_smul] using htwice
    have h := hProj.2 (p + x) hadd
    rwa [show p + x - p = x by abel] at h
  have hformula : moreauGapSq f g ξ = ‖g - f‖ ^ 2 - 2 * inner ℝ f ξ + ‖ξ‖ ^ 2 := by
    unfold moreauGapSq
    rw [show g + ξ - f = (g - f) + ξ by abel, norm_add_sq_real, inner_sub_left]
    ring
  have hgap : ‖g - p‖ ^ 2 ≤ moreauGapSq f g ξ := by
    have h := hProj.2 g hg
    have hz : inner ℝ ξ p ≤ 0 := hξ p hp
    have he : moreauGapSq f g ξ = ‖g - p‖ ^ 2 + ‖f - p - ξ‖ ^ 2 -
        2 * inner ℝ (f - p) (g - p) - 2 * inner ℝ ξ p := by
      simp only [moreauGapSq, ← real_inner_self_eq_norm_sq, inner_sub_left, inner_sub_right,
        inner_add_left, inner_add_right, real_inner_comm]
      ring
    linarith [he, sq_nonneg ‖f - p - ξ‖]
  refine ⟨horth, hpolar, hformula, hgap, ?_⟩
  have hmid :
      4 * ‖p - (1 / 2 : ℝ) • (f + g - ξ)‖ ^ 2 =
        moreauGapSq f g ξ - 2 * inner ℝ g ξ +
          4 * inner ℝ (f - p) (g - p) + 4 * inner ℝ ξ p := by
    rw [← midpoint_norm_sq f g ξ p]
    simp only [moreauGapSq, ← real_inner_self_eq_norm_sq, inner_sub_left, inner_sub_right,
      inner_add_left, inner_add_right, real_inner_smul_right, real_inner_comm]
    ring
  have hprimal := hProj.2 g hg
  have hdual := hξ p hp
  have hbound : ‖p - (1 / 2 : ℝ) • (f + g - ξ)‖ ^ 2 ≤
      (moreauGapSq f g ξ - 2 * inner ℝ g ξ) / 4 := by
    linarith only [hmid, hprimal, hdual]
  refine ⟨hbound, hbound.trans ?_⟩
  unfold moreauGapSq
  linarith only [sq_nonneg ‖g + ξ - f‖]

set_option linter.unusedVariables false in
/-- 3. Stage 2 Eq. (1) & augmented Poisson rejection: exact paired decomposition, null upper bound
`M ≤ -2‖p - m‖² ≤ 0`, and debit-augmented upper-endpoint soundness `M + 2D > 0 → p ∉ C`. -/
theorem pairedCert_exact_identity_and_soundness
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {K C : Set E} {f p g z : E} {D : ℝ}
    (hSub : C ⊆ K) (hProj : IsConeProjection K f p)
    (hg : g ∈ K) (hz : z ∈ polarCone C) :
    (∀ q : E, pairedCertScore f g z =
      2 * inner ℝ (f - q) (g - q) + 2 * inner ℝ q z - (1 / 2) * ‖z - (f + g - (2 : ℝ) • q)‖ ^ 2) ∧
    (p ∈ C → pairedCertScore f g z ≤ -2 * ‖p - (1 / 2 : ℝ) • (f + g - z)‖ ^ 2 ∧
      pairedCertScore f g z ≤ 0) ∧
    (0 ≤ D → D ≤ ‖p - (1 / 2 : ℝ) • (f + g - z)‖ ^ 2 → 0 < pairedCertScore f g z + 2 * D → p ∉ C) := by
  have hpg := hProj.2 g hg
  have hbound (hpC : p ∈ C) :
      pairedCertScore f g z ≤ -2 * ‖p - (1 / 2 : ℝ) • (f + g - z)‖ ^ 2 := by
    have hpz : inner ℝ p z ≤ 0 := by
      rw [real_inner_comm]
      exact hz p hpC
    linarith [paired_score_identity f g z p, midpoint_norm_sq f g z p]
  refine ⟨paired_score_identity f g z, ?_, ?_⟩
  · intro hpC
    exact ⟨hbound hpC, (hbound hpC).trans (by nlinarith [sq_nonneg ‖p - (1 / 2 : ℝ) • (f + g - z)‖])⟩
  · intro _ hD hpos hpC
    linarith [hbound hpC]

/-- 4. Stage 2 §2 fixed-primal obstruction: a single clamped comparator `q ∈ C` with `⟨f - q, g - q⟩ < 0`
strictly blocks all polar paired scores `M(g, z)` and also yields strictly lower clamped energy `‖f - q‖ < ‖f - g‖`. -/
theorem pairedCert_fixed_primal_obstruction
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {C : Set E} {f g q z : E}
    (hq : q ∈ C) (hz : z ∈ polarCone C) :
    pairedCertScore f g z ≤ 2 * inner ℝ (f - q) (g - q) ∧
    ‖f - g‖ ^ 2 - ‖f - q‖ ^ 2 = ‖g - q‖ ^ 2 - 2 * inner ℝ (f - q) (g - q) := by
  have hqz : inner ℝ q z ≤ 0 := by
    rw [real_inner_comm]
    exact hz q hq
  constructor
  · linarith [paired_score_identity f g z q, sq_nonneg ‖z - (f + g - (2 : ℝ) • q)‖]
  · have h : f - g = (f - q) - (g - q) := by abel
    rw [h, norm_sub_sq_real]
    ring

set_option linter.unusedVariables false in
/-- 5. Stage 2 Eq. (4) curl-eliminated orthogonal boundary-energy certificate:
if `p ∈ C ⊆ A ≤ G` and `pA, pG` are orthogonal projections onto `A, G`, then
`‖pG (f - z) - pA (f - z)‖² - ‖pG (f - z - g)‖² + 2⟨g, z⟩ ≤ 0`. -/
theorem boundaryEnergy_orthogonal_cert_soundness
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (A G : Submodule ℝ E) (hAG : A ≤ G)
    {K C : Set E} {f p g z : E} {pA pG : E → E}
    (hpA : ∀ v : E, pA v ∈ A ∧ ∀ a ∈ A, inner ℝ (v - pA v) a = 0)
    (hpG : ∀ v : E, pG v ∈ G ∧ ∀ w ∈ G, inner ℝ (v - pG v) w = 0)
    (hCA : C ⊆ (A : Set E)) (hSub : C ⊆ K) (hKG : K ⊆ (G : Set E))
    (hProj : IsConeProjection K f p) (hg : g ∈ K) (hz : z ∈ polarCone C) (hpC : p ∈ C) :
    ‖pG (f - z) - pA (f - z)‖ ^ 2 - ‖pG (f - z - g)‖ ^ 2 + 2 * inner ℝ g z ≤ 0 := by
  let v := f - z
  have hpA' : p ∈ A := hCA hpC
  have hpG' : p ∈ G := hAG hpA'
  have hgG : g ∈ G := hKG hg
  have hdiff (a : E) (ha : a ∈ A) : inner ℝ (pG v - pA v) a = 0 := by
    have h := (hpG v).2 a (hAG ha)
    have h' := (hpA v).2 a ha
    simp only [inner_sub_left] at h h' ⊢
    linarith
  have hdist : ‖pG v - pA v‖ ^ 2 ≤ ‖pG v - p‖ ^ 2 := by
    have h : pG v - p = (pG v - pA v) + (pA v - p) := by abel
    rw [h, norm_add_sq_real, hdiff _ (A.sub_mem (hpA v).1 hpA')]
    linarith [sq_nonneg ‖pA v - p‖]
  have hshift : pG (v - g) = pG v - g := by
    let d := pG (v - g) - (pG v - g)
    have hdG : d ∈ G := G.sub_mem (hpG (v - g)).1 (G.sub_mem (hpG v).1 hgG)
    have h₁ := (hpG (v - g)).2 d hdG
    have h₂ := (hpG v).2 d hdG
    have hd : inner ℝ d d = 0 := by
      dsimp only [d] at ⊢
      simp only [inner_sub_left] at h₁ h₂ ⊢
      linarith
    exact sub_eq_zero.mp (inner_self_eq_zero.mp hd)
  have hres := (hpG v).2 (g - p) (G.sub_mem hgG hpG')
  have hproj := hProj.2 g hg
  have hpz : inner ℝ z p ≤ 0 := hz p hpC
  have hcross : inner ℝ (pG v - p) (g - p) + inner ℝ g z ≤ 0 := by
    dsimp only [v] at hres ⊢
    simp only [inner_sub_left, inner_sub_right, real_inner_comm] at hres hproj ⊢ hpz
    linarith
  change ‖pG v - pA v‖ ^ 2 - ‖pG (v - g)‖ ^ 2 + 2 * inner ℝ g z ≤ 0
  have h : pG v - g = (pG v - p) - (g - p) := by abel
  have hn : ‖pG (v - g)‖ ^ 2 = ‖pG v - p‖ ^ 2 -
      2 * inner ℝ (pG v - p) (g - p) + ‖g - p‖ ^ 2 := by
    rw [hshift, h, norm_sub_sq_real]
  linarith [sq_nonneg ‖g - p‖]

/-- 6. Stage 2 §4 & Stage 6 directed secant-mean + Poisson-debit lower bound: orthogonal decomposition
along affine mean `e₀`, bubble subspace `d_b`, and perpendicular residual yields a sound lower bound on `⟨r₀, d_p⟩`. -/
theorem secant_mean_and_debit_lower_bound
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {m p r₀ e₀ d_b : E} {R : ℝ}
    (he₀ : e₀ ≠ 0)
    (hed : inner ℝ e₀ d_b = 0)
    (hrd : inner ℝ r₀ d_b = 0)
    (hproj_db : inner ℝ d_b ((p - m) - d_b) = 0)
    (hR : ‖p - m‖ ^ 2 ≤ R) :
    let d_p := p - m
    let E_e := ‖e₀‖ ^ 2
    let I := inner ℝ r₀ e₀
    let J := inner ℝ d_p e₀
    let D := ‖d_b‖ ^ 2
    J ^ 2 / E_e + D ≤ R ∧
    0 ≤ ‖r₀‖ ^ 2 - I ^ 2 / E_e ∧
    I * J / E_e - Real.sqrt ((R - J ^ 2 / E_e - D) * (‖r₀‖ ^ 2 - I ^ 2 / E_e)) ≤ inner ℝ r₀ d_p := by
  dsimp only
  let d := p - m
  let e := ‖e₀‖ ^ 2
  let i := inner ℝ r₀ e₀
  let j := inner ℝ d e₀
  let D := ‖d_b‖ ^ 2
  change j ^ 2 / e + D ≤ R ∧ 0 ≤ ‖r₀‖ ^ 2 - i ^ 2 / e ∧
    i * j / e - Real.sqrt ((R - j ^ 2 / e - D) * (‖r₀‖ ^ 2 - i ^ 2 / e)) ≤ inner ℝ r₀ d
  have he : 0 < e := pow_pos (norm_pos_iff.mpr he₀) _
  let dp := d - (j / e) • e₀ - d_b
  let rp := r₀ - (i / e) • e₀
  have hb : inner ℝ d_b d = D := by
    rw [inner_sub_right, real_inner_self_eq_norm_sq] at hproj_db
    exact sub_eq_zero.mp hproj_db
  have hde : inner ℝ e₀ d = j := real_inner_comm _ _
  have hb' : inner ℝ d d_b = D := (real_inner_comm _ _).trans hb
  have hdp : ‖dp‖ ^ 2 = ‖d‖ ^ 2 - j ^ 2 / e - D := by
    dsimp only [dp]
    simp only [norm_sub_sq_real, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs,
      inner_sub_left, real_inner_smul_left, real_inner_smul_right, hb', hed]
    change ‖d‖ ^ 2 - 2 * (j / e * j) + (j / e) ^ 2 * e -
      2 * (D - j / e * 0) + D = ‖d‖ ^ 2 - j ^ 2 / e - D
    field_simp [he.ne']
    ring
  have hrp : ‖rp‖ ^ 2 = ‖r₀‖ ^ 2 - i ^ 2 / e := by
    dsimp only [rp]
    simp only [norm_sub_sq_real, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs,
      real_inner_smul_right]
    change ‖r₀‖ ^ 2 - 2 * (i / e * i) + (i / e) ^ 2 * e = _
    field_simp [he.ne']
    ring
  have hinner : inner ℝ rp dp = inner ℝ r₀ d - i * j / e := by
    dsimp only [rp, dp]
    simp only [inner_sub_left, inner_sub_right, real_inner_smul_left, real_inner_smul_right,
      hrd, hed, hde, real_inner_self_eq_norm_sq]
    change inner ℝ r₀ d - i / e * j - (j / e * i - j / e * (i / e * e)) -
      (0 - i / e * 0) = _
    field_simp [he.ne']
    ring
  have hdpR : ‖dp‖ ^ 2 ≤ R - j ^ 2 / e - D := by linarith
  have hmul := mul_le_mul_of_nonneg_right hdpR (sq_nonneg ‖rp‖)
  have hsqrt := Real.sqrt_le_sqrt hmul
  rw [← mul_pow, Real.sqrt_sq (mul_nonneg (norm_nonneg _) (norm_nonneg _)), hrp] at hsqrt
  have hcs := neg_le_of_abs_le (abs_real_inner_le_norm rp dp)
  rw [hinner, mul_comm ‖rp‖ ‖dp‖] at hcs
  change ‖d‖ ^ 2 ≤ R at hR
  exact ⟨by linarith only [hR, hdp, sq_nonneg ‖dp‖], hrp ▸ sq_nonneg ‖rp‖,
    by linarith only [hsqrt, hcs]⟩

private theorem integral_poly_zero_to {n : ℕ} (c : Fin n → ℝ) (b : ℝ) :
    (∫ x in (0 : ℝ)..b, ∑ i : Fin n, c i * x ^ (i : ℕ)) =
      ∑ i : Fin n, c i * (b ^ ((i : ℕ) + 1) / ((i : ℝ) + 1)) := by
  rw [intervalIntegral.integral_finsetSum (f := fun i x => c i * x ^ (i : ℕ))
    (fun i _ => (continuous_const.mul (continuous_id.pow (i : ℕ))).intervalIntegrable _ _)]
  apply Finset.sum_congr rfl
  intro i _
  rw [intervalIntegral.integral_const_mul, integral_pow, zero_pow (Nat.succ_ne_zero _), sub_zero]

private theorem simplex_polynomial_integral {n m : ℕ}
    (f : ℝ → ℝ → ℝ) (c : ℝ → Fin n → ℝ) (p : Fin m → ℝ)
    (hf : ∀ u v, f u v = ∑ i : Fin n, c u i * v ^ (i : ℕ))
    (hp : ∀ u, (∑ i : Fin n, c u i * ((1 - u) ^ ((i : ℕ) + 1) / ((i : ℝ) + 1))) =
      ∑ j : Fin m, p j * u ^ (j : ℕ)) :
    Continuous (fun u => (∫ v in (0 : ℝ)..(1 - u), f u v)) ∧
    (∫ u in (0 : ℝ)..1, (∫ v in (0 : ℝ)..(1 - u), f u v)) =
      ∑ j : Fin m, p j * (1 ^ ((j : ℕ) + 1) / ((j : ℝ) + 1)) := by
  have h (u : ℝ) : (∫ v in (0 : ℝ)..(1 - u), f u v) = ∑ j : Fin m, p j * u ^ (j : ℕ) := by
    simp only [hf, integral_poly_zero_to, hp]
  constructor
  · simp_rw [h]
    exact continuous_finsetSum _ (fun j _ => continuous_const.mul (continuous_id.pow (j : ℕ)))
  · simp_rw [h]
    exact integral_poly_zero_to p 1

private theorem integral_add_three {a b : ℝ} {f g h : ℝ → ℝ}
    (hf : IntervalIntegrable f volume a b) (hg : IntervalIntegrable g volume a b)
    (hh : IntervalIntegrable h volume a b) :
    (∫ x in a..b, f x + g x + h x) =
      (∫ x in a..b, f x) + (∫ x in a..b, g x) + (∫ x in a..b, h x) := by
  have hfg : IntervalIntegrable (fun x => f x + g x) volume a b := hf.add hg
  rw [intervalIntegral.integral_add hfg hh, intervalIntegral.integral_add hf hg]

/-- 7. Stage 2 §4 barycentric cubic bubble exact formulas: exact reference-simplex integrals `(1/120, 1/180, 1/360)`,
actual affine-transformed bubble integral `|det| ∫_Δ |∇_x β|² = L_T / (720 a_T)` & volume integral `a_T / 60`,
and bubble projection debit `a_T^3 / (5 L_T) * ((3 - div_m)^2 + curl_m^2)`. -/
theorem barycentric_bubble_poisson_debit
    (v₀ v₁ v₂ : ℝ × ℝ) (div_m curl_m : ℝ) :
    (∫ u in (0 : ℝ)..1, (∫ v in (0 : ℝ)..(1 - u), u * v * (1 - u - v))) = 1 / 120 ∧
    (∫ u in (0 : ℝ)..1, (∫ v in (0 : ℝ)..(1 - u), (v * (1 - 2 * u - v)) ^ 2)) = 1 / 180 ∧
    (∫ u in (0 : ℝ)..1, (∫ v in (0 : ℝ)..(1 - u),
      (v * (1 - 2 * u - v)) * (u * (1 - u - 2 * v)))) = 1 / 360 ∧
    let e₁ := (v₁.1 - v₀.1, v₁.2 - v₀.2)
    let e₂ := (v₂.1 - v₀.1, v₂.2 - v₀.2)
    let e₃ := (v₂.1 - v₁.1, v₂.2 - v₁.2)
    let det := e₁.1 * e₂.2 - e₁.2 * e₂.1
    let aT := |det| / 2
    let LT := (e₁.1 ^ 2 + e₁.2 ^ 2) + (e₂.1 ^ 2 + e₂.2 ^ 2) + (e₃.1 ^ 2 + e₃.2 ^ 2)
    let grad_u : ℝ × ℝ := (e₂.2 / det, -e₂.1 / det)
    let grad_v : ℝ × ℝ := (-e₁.2 / det, e₁.1 / det)
    let gradBeta := fun (u v : ℝ) =>
      ((v * (1 - 2 * u - v)) * grad_u.1 + (u * (1 - u - 2 * v)) * grad_v.1,
       (v * (1 - 2 * u - v)) * grad_u.2 + (u * (1 - u - 2 * v)) * grad_v.2)
    (det ≠ 0 →
      |det| * (∫ u in (0 : ℝ)..1, (∫ v in (0 : ℝ)..(1 - u), u * v * (1 - u - v))) = aT / 60 ∧
      |det| * (∫ u in (0 : ℝ)..1, (∫ v in (0 : ℝ)..(1 - u),
        (gradBeta u v).1 ^ 2 + (gradBeta u v).2 ^ 2)) = LT / (720 * aT) ∧
      0 < LT ∧
      (aT / 60) ^ 2 / (LT / (720 * aT)) = ch3RefBubbleEnergy aT LT ∧
      ∀ {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] (r_err g₁ g₂ : E),
        inner ℝ g₁ g₂ = 0 →
        ‖g₁‖ ^ 2 = LT / (720 * aT) → ‖g₂‖ ^ 2 = LT / (720 * aT) →
        inner ℝ r_err g₁ = (aT / 60) * (3 - div_m) →
        inner ℝ r_err g₂ = (aT / 60) * curl_m →
        ((inner ℝ r_err g₁) ^ 2 / ‖g₁‖ ^ 2 + (inner ℝ r_err g₂) ^ 2 / ‖g₂‖ ^ 2) =
          ch3RefBubbleEnergy aT LT * ((3 - div_m) ^ 2 + curl_m ^ 2)) := by
  obtain ⟨_, hvol⟩ := simplex_polynomial_integral
    (fun u v : ℝ => u * v * (1 - u - v))
    (fun u => ![0, u * (1 - u), -u])
    ![0, 1 / 6, -1 / 2, 1 / 2, -1 / 6]
    (by intro u v; norm_num [Fin.sum_univ_succ]; ring)
    (by intro u; norm_num [Fin.sum_univ_succ]; ring)
  norm_num [Fin.sum_univ_succ] at hvol
  obtain ⟨hAA_cont, hAA⟩ := simplex_polynomial_integral
    (fun u v : ℝ => (v * (1 - 2 * u - v)) ^ 2)
    (fun u => ![0, 0, (1 - 2 * u) ^ 2, -2 * (1 - 2 * u), 1])
    ![1 / 30, -1 / 3, 4 / 3, -7 / 3, 11 / 6, -8 / 15]
    (by intro u v; norm_num [Fin.sum_univ_succ]; ring)
    (by intro u; norm_num [Fin.sum_univ_succ]; ring)
  norm_num [Fin.sum_univ_succ] at hAA
  obtain ⟨hAB_cont, hAB⟩ := simplex_polynomial_integral
    (fun u v : ℝ => (v * (1 - 2 * u - v)) * (u * (1 - u - 2 * v)))
    (fun u => ![0, u * (1 - 2 * u) * (1 - u), -u * (2 * (1 - 2 * u) + (1 - u)), 2 * u])
    ![0, 0, 1 / 6, -1 / 2, 1 / 2, -1 / 6]
    (by intro u v; norm_num [Fin.sum_univ_succ]; ring)
    (by intro u; norm_num [Fin.sum_univ_succ]; ring)
  norm_num [Fin.sum_univ_succ] at hAB
  obtain ⟨hBB_cont, hBB⟩ := simplex_polynomial_integral
    (fun u v : ℝ => (u * (1 - u - 2 * v)) ^ 2)
    (fun u => ![u ^ 2 * (1 - u) ^ 2, -4 * u ^ 2 * (1 - u), 4 * u ^ 2])
    ![0, 0, 1 / 3, -1, 1, -1 / 3]
    (by intro u v; norm_num [Fin.sum_univ_succ]; ring)
    (by intro u; norm_num [Fin.sum_univ_succ]; ring)
  norm_num [Fin.sum_univ_succ] at hBB
  refine ⟨hvol, hAA, hAB, ?_⟩
  intro e₁ e₂ e₃ det aT LT grad_u grad_v gradBeta hdet
  let A := fun u v : ℝ => v * (1 - 2 * u - v)
  let B := fun u v : ℝ => u * (1 - u - 2 * v)
  let c₁ := grad_u.1 ^ 2 + grad_u.2 ^ 2
  let c₂ := grad_v.1 ^ 2 + grad_v.2 ^ 2
  let c₃ := 2 * (grad_u.1 * grad_v.1 + grad_u.2 * grad_v.2)
  have hExpand (u v : ℝ) :
      (gradBeta u v).1 ^ 2 + (gradBeta u v).2 ^ 2 =
        c₁ * (A u v) ^ 2 + c₂ * (B u v) ^ 2 + c₃ * (A u v * B u v) := by
    dsimp only [gradBeta, A, B, c₁, c₂, c₃]
    ring
  have hIntegrate (u : ℝ) :
      (∫ v in (0 : ℝ)..(1 - u), (gradBeta u v).1 ^ 2 + (gradBeta u v).2 ^ 2) =
        c₁ * (∫ v in (0 : ℝ)..(1 - u), (A u v) ^ 2) +
        c₂ * (∫ v in (0 : ℝ)..(1 - u), (B u v) ^ 2) +
        c₃ * (∫ v in (0 : ℝ)..(1 - u), A u v * B u v) := by
    have hA : Continuous (fun v => c₁ * (A u v) ^ 2) := by dsimp only [A]; fun_prop
    have hB : Continuous (fun v => c₂ * (B u v) ^ 2) := by dsimp only [B]; fun_prop
    have hC : Continuous (fun v => c₃ * (A u v * B u v)) := by dsimp only [A, B]; fun_prop
    simp_rw [hExpand]
    rw [integral_add_three (hA.intervalIntegrable _ _) (hB.intervalIntegrable _ _)
      (hC.intervalIntegrable _ _)]
    simp only [intervalIntegral.integral_const_mul]
  have hgrad :
      (∫ u in (0 : ℝ)..1, (∫ v in (0 : ℝ)..(1 - u),
        (gradBeta u v).1 ^ 2 + (gradBeta u v).2 ^ 2)) =
        c₁ / 180 + c₂ / 180 + c₃ / 360 := by
    have h₁ : Continuous (fun u => c₁ * (∫ v in (0 : ℝ)..(1 - u), (A u v) ^ 2)) :=
      continuous_const.mul hAA_cont
    have h₂ : Continuous (fun u => c₂ * (∫ v in (0 : ℝ)..(1 - u), (B u v) ^ 2)) :=
      continuous_const.mul hBB_cont
    have h₃ : Continuous (fun u => c₃ * (∫ v in (0 : ℝ)..(1 - u), A u v * B u v)) :=
      continuous_const.mul hAB_cont
    simp_rw [hIntegrate]
    rw [integral_add_three (h₁.intervalIntegrable _ _) (h₂.intervalIntegrable _ _)
      (h₃.intervalIntegrable _ _)]
    simp only [intervalIntegral.integral_const_mul, A, B, hAA, hBB, hAB]
    ring
  have hposDet : 0 < |det| := abs_pos.mpr hdet
  have hposA : 0 < aT := div_pos hposDet (by norm_num)
  have hposLT : 0 < LT := by
    by_contra! h
    have h₁ : e₁.1 = 0 := by
      dsimp only [LT] at h
      nlinarith [sq_nonneg e₁.2, sq_nonneg e₂.1, sq_nonneg e₂.2, sq_nonneg e₃.1, sq_nonneg e₃.2]
    have h₂ : e₁.2 = 0 := by
      dsimp only [LT] at h
      nlinarith [sq_nonneg e₁.1, sq_nonneg e₂.1, sq_nonneg e₂.2, sq_nonneg e₃.1, sq_nonneg e₃.2]
    apply hdet
    change e₁.1 * e₂.2 - e₁.2 * e₂.1 = 0
    simp [h₁, h₂]
  have hen : (aT / 60) ^ 2 / (LT / (720 * aT)) = ch3RefBubbleEnergy aT LT := by
    unfold ch3RefBubbleEnergy
    field_simp [hposA.ne', hposLT.ne']
    ring
  refine ⟨?_, ?_, hposLT, hen, ?_⟩
  · rw [hvol]
    change |det| * (1 / 120) = (|det| / 2) / 60
    ring
  · rw [hgrad]
    have habs : |det| ^ 2 = det ^ 2 := sq_abs det
    change |det| * (c₁ / 180 + c₂ / 180 + c₃ / 360) = LT / (720 * (|det| / 2))
    dsimp only [c₁, c₂, c₃, grad_u, grad_v, LT, Prod.fst, Prod.snd]
    field_simp [hdet, hposDet.ne']
    rw [habs]
    dsimp only [e₁, e₂, e₃, Prod.fst, Prod.snd]
    ring
  · intro E _ _ r_err g₁ g₂ _ hg₁ hg₂ hr₁ hr₂
    rw [hg₁, hg₂, hr₁, hr₂, ← hen]
    ring

set_option linter.unusedVariables false in
/-- 8. Ch. 3 §3.4 Eq. (7): for `G(s) = U(s/2, s/2)` with diagonal band derivative `ch3BandSlope` on `(r, S_*]`
and `G'` locally absolutely continuous with `G'' < 3/2` a.e. on `(S_*, 2)`, `B(s) = G'(s) - 3s/2`
is strictly increasing on `(r, S_*]`, strictly decreasing on `[S_*, 2)`, uniquely maximized at `S_*`, and `-G'(S_*) = κ(S_*)`. -/
theorem ch3_diagonal_B_unique_maximizer
    {r SStar : ℝ} {U : ℝ × ℝ → ℝ} {G G' G'' : ℝ → ℝ}
    (hr : 0 < r) (hrS : r < SStar) (hS : SStar ≤ Real.sqrt (2 / 3))
    (hDiag : ∀ s ∈ Set.Ioo r 2, G s = U (s / 2, s / 2))
    (hDerivG : ∀ s ∈ Set.Ioo r 2, HasDerivAt G (G' s) s)
    (hBand : ∀ s ∈ Set.Ioc r SStar, G' s = ch3BandSlope s)
    (hFTC_G' : ∀ s₁ s₂ : ℝ, SStar ≤ s₁ → s₁ ≤ s₂ → s₂ < 2 →
      IntervalIntegrable G'' volume s₁ s₂ ∧ G' s₂ - G' s₁ = ∫ t in s₁..s₂, G'' t)
    (hUpperDD : ∀ᵐ t ∂(volume.restrict (Set.Ioo SStar 2)), G'' t < 3 / 2) :
    let B := fun s => G' s - (3 / 2) * s
    StrictMonoOn B (Set.Ioc r SStar) ∧
    StrictAntiOn B (Set.Ico SStar 2) ∧
    (∀ s ∈ Set.Ioo r 2, s ≠ SStar → B s < B SStar) ∧
    -G' SStar = F06FormalEconLab.Ch2.kappa SStar := by
  dsimp only
  have hs₀ : 0 < SStar := hr.trans hrS
  have hsqrt := Real.sq_sqrt (show (0 : ℝ) ≤ 2 / 3 by norm_num)
  have hsquare : SStar ^ 2 ≤ 2 / 3 := by
    rw [← hsqrt]
    exact pow_le_pow_left₀ hs₀.le hS 2
  have hs₂ : SStar < 2 := by nlinarith
  have hmono : StrictMonoOn (fun s => G' s - (3 / 2) * s) (Set.Ioc r SStar) := by
    intro a ha b hb hab
    have ha₀ : 0 < a := hr.trans ha.1
    have hb₀ : 0 < b := ha₀.trans hab
    have hprod : a * b < 2 / 3 := by
      calc
        a * b < b * b := mul_lt_mul_of_pos_right hab hb₀
        _ ≤ SStar * SStar := mul_le_mul hb.2 hb.2 hb₀.le hs₀.le
        _ ≤ 2 / 3 := by simpa only [pow_two] using hsquare
    change G' a - (3 / 2) * a < G' b - (3 / 2) * b
    rw [hBand _ ha, hBand _ hb]
    unfold ch3BandSlope
    have hfactor : 0 < (b - a) * (2 - 3 * a * b) := mul_pos (sub_pos.mpr hab)
      (by linarith)
    suffices h : 0 < (3 * b / 4 - 1 / (2 * b) - 3 / 2 * b -
        (3 * a / 4 - 1 / (2 * a) - 3 / 2 * a)) * (4 * a * b) by
      exact sub_pos.mp (pos_of_mul_pos_left h (by positivity))
    convert hfactor using 1
    field_simp [ha₀.ne', hb₀.ne']
    ring
  have hanti : StrictAntiOn (fun s => G' s - (3 / 2) * s) (Set.Ico SStar 2) := by
    intro a ha b hb hab
    obtain ⟨hi, he⟩ := hFTC_G' a b ha.1 hab.le hb.2
    let F : ℝ → ℝ := fun t => 3 / 2 - G'' t
    have hfi : IntervalIntegrable F volume a b := intervalIntegrable_const.sub hi
    have hsub : Set.Ioc a b ⊆ Set.Ioo SStar 2 := fun _ ht =>
      ⟨ha.1.trans_lt ht.1, ht.2.trans_lt hb.2⟩
    have hpos : ∀ᵐ t ∂(volume.restrict (Set.Ioc a b)), 0 < F t :=
      (ae_restrict_of_ae_restrict_of_subset hsub hUpperDD).mono
        (fun _ ht => sub_pos.mpr ht)
    have hμ : volume (Set.Ioc a b) ≠ 0 := by
      rw [Real.volume_Ioc]
      exact (ENNReal.ofReal_pos.mpr (sub_pos.mpr hab)).ne'
    have hI : 0 < (∫ t in a..b, F t) := by
      rw [intervalIntegral.integral_of_le hab.le]
      apply (setIntegral_pos_iff_support_of_nonneg_ae (hpos.mono fun _ ht => ht.le)
        hfi.1).mpr
      have hsupport : Function.support F ∩ Set.Ioc a b =ᵐ[volume] Set.Ioc a b := by
        have hsupp := (ae_restrict_iff' measurableSet_Ioc).mp hpos
        filter_upwards [hsupp] with t ht
        exact ⟨And.right, fun h => ⟨(ht h).ne', h⟩⟩
      exact pos_iff_ne_zero.mpr ((measure_congr hsupport).trans_ne hμ)
    have hrewrite : (∫ t in a..b, F t) = (3 / 2) * (b - a) - (G' b - G' a) := by
      dsimp only [F]
      rw [intervalIntegral.integral_sub intervalIntegrable_const hi,
        intervalIntegral.integral_const, ← he]
      simp [smul_eq_mul, mul_comm]
    linarith [hrewrite]
  refine ⟨hmono, hanti, ?_, ?_⟩
  · intro s hs hne
    rcases lt_or_gt_of_ne hne with h | h
    · exact hmono ⟨hs.1, h.le⟩ ⟨hrS, le_rfl⟩ h
    · exact hanti ⟨le_rfl, hs₂⟩ ⟨h.le, hs.2⟩ h
  · rw [hBand SStar ⟨hrS, le_rfl⟩]
    unfold ch3BandSlope F06FormalEconLab.Ch2.kappa
    ring

set_option linter.unusedVariables false in
/-- 9. Ch. 3 §3.5 Eqs. (8)–(9): point-value finite-difference lower & upper tests certify `l < S_*` and `S_* < u₀`
using only differentiability of `G` (`B` antitone on `[S_*, 2)`) and cut-constancy of `U` along `(r, S_*]`. -/
theorem ch3_point_value_lower_and_upper_tests
    {r SStar : ℝ} (hr : 0 < r) (hrS : r < SStar) (hS : SStar < 2)
    (G G' : ℝ → ℝ)
    (hDeriv : ∀ t ∈ Set.Ioo r 2, HasDerivAt G (G' t) t)
    (hAnti : AntitoneOn (fun t => G' t - (3 / 2) * t) (Set.Ico SStar 2))
    (U : ℝ × ℝ → ℝ)
    (hCutConstU : ∀ y₁ y₂ : ℝ × ℝ,
      y₁ ∈ F06FormalEconLab.Ch2.unitClosedSquare → y₂ ∈ F06FormalEconLab.Ch2.unitClosedSquare →
      y₁.1 + y₁.2 = y₂.1 + y₂.2 → r < y₁.1 + y₁.2 → y₁.1 + y₁.2 ≤ SStar → U y₁ = U y₂) :
    (∀ l s h : ℝ, 0 < h → r < s - h → s + h < 2 → l ≤ s - h →
      (3 / 2) * h ^ 2 < G (s + h) - 2 * G s + G (s - h) → l < SStar) ∧
    (∀ u₀ s τ : ℝ, r < s → s ≤ u₀ → 0 < τ →
      (s / 2, s / 2) ∈ F06FormalEconLab.Ch2.unitClosedSquare →
      (s / 2 + τ, s / 2 - τ) ∈ F06FormalEconLab.Ch2.unitClosedSquare →
      (s / 2 - τ, s / 2 + τ) ∈ F06FormalEconLab.Ch2.unitClosedSquare →
      0 < U (s / 2 + τ, s / 2 - τ) + U (s / 2 - τ, s / 2 + τ) - 2 * U (s / 2, s / 2) →
      SStar < u₀) := by
  constructor
  · intro l s h hh hleft hright hl hgap
    by_contra! hSle
    let Φ : ℝ → ℝ := fun t => G t - (3 / 4) * t ^ 2
    let B : ℝ → ℝ := fun t => G' t - (3 / 2) * t
    have hΦ (t : ℝ) (ht : t ∈ Set.Ioo r 2) : HasDerivAt Φ (B t) t := by
      convert (hDeriv t ht).sub (((hasDerivAt_id t).pow 2).const_mul (3 / 4 : ℝ)) using 1
      · rfl
      · simp [B, id]
        ring
    have hMVT (a b : ℝ) (ha : r < a) (hab : a < b) (hb : b < 2) :
        ∃ c ∈ Set.Ioo a b, Φ b - Φ a = B c * (b - a) := by
      have hcont : ContinuousOn Φ (Set.Icc a b) := fun t ht =>
        (hΦ t ⟨ha.trans_le ht.1, ht.2.trans_lt hb⟩).continuousAt.continuousWithinAt
      obtain ⟨c, hc, he⟩ := exists_hasDerivAt_eq_slope Φ B hab hcont
        (fun t ht => hΦ t ⟨ha.trans ht.1, ht.2.trans hb⟩)
      exact ⟨c, hc, ((eq_div_iff (sub_ne_zero.mpr hab.ne')).mp he).symm⟩
    obtain ⟨c₁, hc₁, he₁⟩ := hMVT (s - h) s hleft (by linarith) (by linarith)
    obtain ⟨c₂, hc₂, he₂⟩ := hMVT s (s + h) (by linarith) (by linarith) hright
    have hB : B c₂ ≤ B c₁ := hAnti
      ⟨by linarith [hc₁.1], by linarith [hc₁.2]⟩
      ⟨by linarith [hc₂.1], hc₂.2.trans hright⟩ (hc₁.2.trans hc₂.1).le
    have hmul := mul_le_mul_of_nonneg_right hB hh.le
    rw [show s - (s - h) = h by ring] at he₁
    rw [show s + h - s = h by ring] at he₂
    dsimp only [Φ] at he₁ he₂
    nlinarith only [hmul, he₁, he₂, hgap]
  · intro u₀ s τ hrs hsu _ hmid hplus hminus hgap
    by_contra! hu
    have h₁ := hCutConstU _ _ hplus hmid (by dsimp; ring)
      (by dsimp; linarith) (by dsimp; linarith)
    have h₂ := hCutConstU _ _ hminus hmid (by dsimp; ring)
      (by dsimp; linarith) (by dsimp; linarith)
    linarith

/-- 10. Ch. 3 §3.6 & Stage 2 Appendix A: strict bracket transfer `(l < S_* < u) ⇒ (κ(u) < a_* < κ(l))`,
and nonnegativity + even-symmetry flatness characterization of `ch3CutTraceMoment b u = ∫_{-b}^b (d² - b²/3) u(d) dd`. -/
theorem ch3_bracket_transfer_to_aStar_and_cutTraceMoment_nonneg :
    (∀ SStar aStar l u : ℝ, Ch3ThresholdBracketSpec SStar aStar l u →
      F06FormalEconLab.Ch2.kappa u < aStar ∧
      aStar < F06FormalEconLab.Ch2.kappa l ∧
      0 < F06FormalEconLab.Ch2.kappa l - F06FormalEconLab.Ch2.kappa u) ∧
    (∀ (b : ℝ) (u : ℝ → ℝ), 0 < b →
      ContinuousOn u (Set.Icc (-b) b) → ConvexOn ℝ (Set.Icc (-b) b) u →
      0 ≤ ch3CutTraceMoment b u ∧
      ((∀ d ∈ Set.Icc (-b) b, u (-d) = u d) →
        (ch3CutTraceMoment b u = 0 ↔ ∀ d ∈ Set.Icc (-b) b, u d = u 0))) := by
  constructor
  · intro SStar aStar l u h
    obtain ⟨hl, hlS, hSu, rfl⟩ := h
    have hκ (a b : ℝ) (ha : 0 < a) (hab : a < b) :
        F06FormalEconLab.Ch2.kappa b < F06FormalEconLab.Ch2.kappa a := by
      have hb := ha.trans hab
      have hrec : 1 / (2 * b) < 1 / (2 * a) :=
        one_div_lt_one_div_of_lt (by positivity) (by linarith)
      unfold F06FormalEconLab.Ch2.kappa
      linarith
    have h₁ := hκ SStar u (hl.trans hlS) hSu
    have h₂ := hκ l SStar hl hlS
    exact ⟨h₁, h₂, sub_pos.mpr (h₁.trans h₂)⟩
  · intro b u hb hu hc
    let w : ℝ → ℝ := fun d => u d + u (-d)
    let k : ℝ → ℝ := fun d => d ^ 2 - b ^ 2 / 3
    let s := b / Real.sqrt 3
    let F : ℝ → ℝ := fun d => k d * (w d - w s)
    have hw : MonotoneOn w (Set.Icc 0 b) := by
      intro x hx y hy hxy
      by_cases h : y = 0
      · have hx₀ : x = 0 := le_antisymm (h ▸ hxy) hx.1
        rw [hx₀, h]
      have hy₀ : 0 < y := lt_of_le_of_ne hy.1 (Ne.symm h)
      let a := (1 + x / y) / 2
      let c := (1 - x / y) / 2
      have ha : 0 ≤ a :=
        div_nonneg (add_nonneg zero_le_one (div_nonneg hx.1 hy₀.le)) (by norm_num)
      have hcoef : x / y ≤ 1 := (div_le_iff₀ hy₀).mpr (by simpa using hxy)
      have hc₀ : 0 ≤ c := by dsimp [c]; linarith
      have hac : a + c = 1 := by dsimp [a, c]; ring
      have hca : c + a = 1 := by linarith
      have hy' : y ∈ Set.Icc (-b) b := ⟨by linarith [hy.1], hy.2⟩
      have hny : -y ∈ Set.Icc (-b) b := ⟨by linarith [hy.2], by linarith [hy.1]⟩
      have h₁ := hc.2 hy' hny ha hc₀ hac
      have h₂ := hc.2 hy' hny hc₀ ha hca
      have he₁ : a • y + c • (-y) = x := by
        simp only [smul_eq_mul, a, c]
        field_simp [h]
        ring
      have he₂ : c • y + a • (-y) = -x := by
        simp only [smul_eq_mul, a, c]
        field_simp [h]
        ring
      rw [he₁, smul_eq_mul, smul_eq_mul] at h₁
      rw [he₂, smul_eq_mul, smul_eq_mul] at h₂
      dsimp only [w]
      nlinarith only [h₁, h₂, congrArg (fun t => t * u y) hac,
        congrArg (fun t => t * u (-y)) hac]
    have hsqrt : (Real.sqrt 3) ^ 2 = 3 := Real.sq_sqrt (by norm_num)
    have hsr : 0 < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)
    have hs₀ : 0 < s := div_pos hb hsr
    have hs₂ : s ^ 2 = b ^ 2 / 3 := by
      dsimp only [s]
      rw [div_pow, hsqrt]
    have hsb : s < b := by
      by_contra! h
      nlinarith [mul_nonneg (sub_nonneg.mpr h) (add_nonneg hs₀.le hb.le)]
    have hs : s ∈ Set.Icc 0 b := ⟨hs₀.le, hsb.le⟩
    have hk (d : ℝ) : k d = (d - s) * (d + s) := by
      dsimp only [k]
      rw [← hs₂]
      ring
    have hF (d : ℝ) (hd : d ∈ Set.Icc 0 b) : 0 ≤ F d := by
      have hsum : 0 ≤ d + s := add_nonneg hd.1 hs.1
      dsimp only [F]
      rw [hk]
      rcases le_total d s with h | h
      · exact mul_nonneg_of_nonpos_of_nonpos (mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr h) hsum)
          (sub_nonpos.mpr (hw hd hs h))
      · exact mul_nonneg (mul_nonneg (sub_nonneg.mpr h) hsum) (sub_nonneg.mpr (hw hs hd h))
    have hkc : Continuous k := by dsimp only [k]; fun_prop
    have huw : ContinuousOn u (Set.Icc 0 b) :=
      hu.mono (fun _ hd => ⟨(neg_nonpos.mpr hb.le).trans hd.1, hd.2⟩)
    have hun : ContinuousOn (fun d => u (-d)) (Set.Icc 0 b) :=
      hu.comp continuous_neg.continuousOn (by
        intro d hd
        exact ⟨neg_le_neg hd.2, (neg_nonpos.mpr hd.1).trans hb.le⟩)
    have hwc : ContinuousOn w (Set.Icc 0 b) := huw.add hun
    have hFc : ContinuousOn F (Set.Icc 0 b) := hkc.continuousOn.mul (hwc.sub continuousOn_const)
    have hfold : ch3CutTraceMoment b u = (∫ d in (0 : ℝ)..b, k d * w d) := by
      let f : ℝ → ℝ := fun d => k d * u d
      have hfc := hkc.continuousOn.mul hu
      have hsub : Set.Icc (-b) 0 ⊆ Set.Icc (-b) b :=
        fun _ hd => ⟨hd.1, hd.2.trans hb.le⟩
      have h₁ : IntervalIntegrable f volume (-b) 0 :=
        (hfc.mono hsub).intervalIntegrable_of_Icc
          (neg_nonpos.mpr hb.le)
      have h₂ : IntervalIntegrable f volume 0 b :=
        (hkc.continuousOn.mul huw).intervalIntegrable_of_Icc hb.le
      have h₃ : IntervalIntegrable (fun d => f (-d)) volume 0 b :=
        ((hkc.comp continuous_neg).continuousOn.mul hun).intervalIntegrable_of_Icc hb.le
      change (∫ d in (-b)..b, f d) = _
      rw [← intervalIntegral.integral_add_adjacent_intervals h₁ h₂,
        ← (show (∫ d in (0 : ℝ)..b, f (-d)) = (∫ d in (-b)..0, f d) by
          simpa only [neg_zero] using intervalIntegral.integral_comp_neg (f := f) (a := 0) (b := b)),
        ← intervalIntegral.integral_add h₃ h₂]
      apply intervalIntegral.integral_congr
      intro d _
      dsimp only [f, k, w]
      ring
    have hkzero : (∫ d in (0 : ℝ)..b, k d) = 0 := by
      dsimp only [k]
      have hi : IntervalIntegrable (fun d : ℝ => d ^ 2) volume 0 b :=
        (continuous_id.pow 2).intervalIntegrable _ _
      rw [intervalIntegral.integral_sub hi intervalIntegrable_const,
        integral_pow, intervalIntegral.integral_const]
      simp [smul_eq_mul]
      ring
    have hmoment : ch3CutTraceMoment b u = (∫ d in (0 : ℝ)..b, F d) := by
      rw [hfold]
      have hrewrite : F = fun d => k d * w d - w s * k d := by
        funext d
        dsimp only [F]
        ring
      have h₁ : IntervalIntegrable (fun d => k d * w d) volume 0 b :=
        (hkc.continuousOn.mul hwc).intervalIntegrable_of_Icc hb.le
      have h₂ : IntervalIntegrable (fun d => w s * k d) volume 0 b :=
        (continuous_const.mul hkc).intervalIntegrable _ _
      rw [hrewrite, intervalIntegral.integral_sub h₁ h₂,
        intervalIntegral.integral_const_mul, hkzero, mul_zero, sub_zero]
    refine ⟨hmoment ▸ intervalIntegral.integral_nonneg hb.le hF, ?_⟩
    intro heven
    constructor
    · intro hzero
      have hz : ∀ d ∈ Set.Icc 0 b, F d = 0 := by
        intro d hd
        by_contra hn
        have hp : 0 < (∫ t in (0 : ℝ)..b, F t) := by
          simpa only [intervalIntegral.integral_zero] using
            (intervalIntegral.integral_lt_integral_of_continuousOn_of_le_of_exists_lt
              hb continuousOn_const hFc (fun t ht => hF t (Set.Ioc_subset_Icc_self ht))
              ⟨d, hd, lt_of_le_of_ne (hF d hd) (Ne.symm hn)⟩)
        exact hp.ne' (hmoment ▸ hzero)
      have hwflat (d : ℝ) (hd : d ∈ Set.Icc 0 b) : w d = w s := by
        by_cases hds : d = s
        · rw [hds]
        have hk' : k d ≠ 0 := by
          rw [hk]
          exact mul_ne_zero (sub_ne_zero.mpr hds) (add_pos_of_nonneg_of_pos hd.1 hs₀).ne'
        exact sub_eq_zero.mp ((mul_eq_zero.mp (hz d hd)).resolve_left hk')
      have hu' (d : ℝ) (hd : d ∈ Set.Icc 0 b) : u d = u 0 := by
        have hw' := (hwflat d hd).trans (hwflat 0 ⟨le_rfl, hb.le⟩).symm
        dsimp only [w] at hw'
        rw [heven d ⟨(neg_nonpos.mpr hb.le).trans hd.1, hd.2⟩, neg_zero] at hw'
        linarith
      intro d hd
      rcases le_total 0 d with h | h
      · exact hu' d ⟨h, hd.2⟩
      · rw [← heven d hd]
        exact hu' (-d) ⟨neg_nonneg.mpr h, by linarith [hd.1]⟩
    · intro hflat
      rw [hmoment]
      calc
        (∫ d in (0 : ℝ)..b, F d) = (∫ _ in (0 : ℝ)..b, (0 : ℝ)) := by
          apply intervalIntegral.integral_congr
          rw [Set.uIcc_of_le hb.le]
          intro d hd
          have hpos (t : ℝ) (ht : t ∈ Set.Icc 0 b) : w t = u 0 + u 0 := by
            dsimp only [w]
            rw [hflat t ⟨(neg_nonpos.mpr hb.le).trans ht.1, ht.2⟩,
              hflat (-t) ⟨neg_le_neg ht.2, (neg_nonpos.mpr ht.1).trans hb.le⟩]
          simp [F, hpos d hd, hpos s hs]
        _ = 0 := intervalIntegral.integral_zero

end F06FormalEconLab.Ch3
