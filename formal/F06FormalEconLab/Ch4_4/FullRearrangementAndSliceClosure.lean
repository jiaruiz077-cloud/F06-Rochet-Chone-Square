import F06FormalEconLab.Ch4_4.ConcreteAffineLiftAndC11Closure
import Mathlib.Analysis.Calculus.Rademacher
import Mathlib.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun

namespace F06FormalEconLab.Ch4_4

open Set MeasureTheory Filter
open F06FormalEconLab.Ch2
open scoped NNReal Topology

private abbrev unitInterval := Icc (0 : ℝ) 1

private def sliceFiber (F : ℝ × ℝ → ℝ) (z c : ℝ) : Set ℝ :=
  {u ∈ unitInterval | F (u, z) ≤ c}

private def sliceLevels (F : ℝ × ℝ → ℝ) (s z : ℝ) : Set ℝ :=
  {c | (sliceFiber F z c).Nonempty ∧ s ≤ (volume (sliceFiber F z c)).toReal}

private theorem slice_continuous {F : ℝ × ℝ → ℝ}
    (hF : ContinuousOn F unitClosedSquare) {z : ℝ} (hz : z ∈ unitInterval) :
    ContinuousOn (fun u : ℝ => F (u, z)) unitInterval :=
  hF.comp (continuous_id.prodMk continuous_const).continuousOn (fun _ hu => ⟨hu, hz⟩)

private theorem slice_levels_nonempty {F : ℝ × ℝ → ℝ}
    (hF : ContinuousOn F unitClosedSquare) {s z : ℝ}
    (hs : s ∈ unitInterval) (hz : z ∈ unitInterval) :
    (sliceLevels F s z).Nonempty := by
  obtain ⟨u, hu, hmax⟩ :=
    isCompact_Icc.exists_isMaxOn (nonempty_Icc.mpr zero_le_one) (slice_continuous hF hz)
  have heq : sliceFiber F z (F (u, z)) = unitInterval :=
    Set.Subset.antisymm (fun _ hx => hx.1) (fun _ hx => ⟨hx, hmax hx⟩)
  refine ⟨F (u, z), ?_⟩
  change (sliceFiber F z (F (u, z))).Nonempty ∧ s ≤ _
  rw [heq, Real.volume_Icc, sub_zero, ENNReal.toReal_ofReal zero_le_one]
  exact ⟨⟨u, hu⟩, hs.2⟩

private theorem slice_levels_bdd {F : ℝ × ℝ → ℝ}
    (hF : ContinuousOn F unitClosedSquare) {s z : ℝ} (hz : z ∈ unitInterval) :
    BddBelow (sliceLevels F s z) := by
  obtain ⟨u, _, hmin⟩ :=
    isCompact_Icc.exists_isMinOn (nonempty_Icc.mpr zero_le_one) (slice_continuous hF hz)
  exact ⟨F (u, z), fun _ hc => by
    obtain ⟨v, hv, hvc⟩ := hc.1
    exact (hmin hv).trans hvc⟩

private theorem slice_fiber_interval {F : ℝ × ℝ → ℝ}
    (hc : ConvexOn ℝ unitClosedSquare F) (ht : ContinuousOn F unitClosedSquare)
    {z c : ℝ} (hz : z ∈ unitInterval) (hne : (sliceFiber F z c).Nonempty) :
    ∃ l u : ℝ, l ≤ u ∧ sliceFiber F z c = Icc l u := by
  have hcompact : IsCompact (sliceFiber F z c) := by
    change IsCompact (unitInterval ∩ (fun s : ℝ => F (s, z)) ⁻¹' Iic c)
    exact isCompact_Icc.of_isClosed_subset
      ((slice_continuous ht hz).preimage_isClosed_of_isClosed isClosed_Icc isClosed_Iic)
      inter_subset_left
  obtain ⟨l, hl, hmin⟩ := hcompact.exists_isMinOn hne continuous_id.continuousOn
  obtain ⟨u, hu, hmax⟩ := hcompact.exists_isMaxOn hne continuous_id.continuousOn
  have hconvex : Convex ℝ (sliceFiber F z c) := by
    intro x hx y hy a b ha hb hab
    have hz' : a * z + b * z = z := by rw [← add_mul, hab, one_mul]
    have hc' : a * c + b * c = c := by rw [← add_mul, hab, one_mul]
    simpa [sliceFiber, smul_eq_mul, hz', hc'] using
      (sliceSort1_minkowski_fiber_inclusion hc hz hz ha hb hab hx hy :
        a * x + b * y ∈ unitInterval ∧ F (a * x + b * y, a * z + b * z) ≤ a * c + b * c)
  refine ⟨l, u, hmin hu, Subset.antisymm (fun _ hx => ⟨hmin hx, hmax hx⟩) ?_⟩
  rw [← segment_eq_Icc (hmin hu)]
  exact hconvex.segment_subset hl hu

private theorem slice_fiber_length_mono {F : ℝ × ℝ → ℝ} {z c : ℝ}
    {l u : ℝ} (hlu : l ≤ u) (hsub : Icc l u ⊆ sliceFiber F z c) :
    u - l ≤ (volume (sliceFiber F z c)).toReal := by
  have hunit : volume unitInterval ≠ ⊤ := by
    change volume (Icc (0 : ℝ) 1) ≠ ⊤
    rw [Real.volume_Icc]
    exact ENNReal.ofReal_ne_top
  have hfinite : volume (sliceFiber F z c) ≠ ⊤ :=
    ne_top_of_le_ne_top hunit
      (measure_mono (show sliceFiber F z c ⊆ unitInterval from fun _ hx => hx.1))
  simpa only [Real.volume_Icc, ENNReal.toReal_ofReal (sub_nonneg.mpr hlu)]
    using ENNReal.toReal_mono hfinite (measure_mono hsub)

private theorem slice_sort_le {F : ℝ × ℝ → ℝ} (ht : ContinuousOn F unitClosedSquare)
    {s z c : ℝ} (hz : z ∈ unitInterval) (hc : c ∈ sliceLevels F s z) :
    sliceSort1 F (s, z) ≤ c :=
  csInf_le (slice_levels_bdd ht hz) hc

/-- Joint convexity follows from the lengths of interpolated sublevel intervals. -/
theorem sliceSort1_convexOn {F : ℝ × ℝ → ℝ}
    (hc : ConvexOn ℝ unitClosedSquare F) (ht : ContinuousOn F unitClosedSquare) :
    ConvexOn ℝ unitClosedSquare (sliceSort1 F) := by
  refine ⟨hc.1, fun x hx y hy a b ha hb hab => ?_⟩
  apply le_of_forall_pos_le_add
  intro ε hε
  obtain ⟨cx, hcx, hcxlt⟩ :=
    exists_lt_of_csInf_lt (slice_levels_nonempty ht hx.1 hx.2)
      (show sInf (sliceLevels F x.1 x.2) < sliceSort1 F x + ε by
        change sliceSort1 F x < sliceSort1 F x + ε
        linarith)
  obtain ⟨cy, hcy, hcylt⟩ :=
    exists_lt_of_csInf_lt (slice_levels_nonempty ht hy.1 hy.2)
      (show sInf (sliceLevels F y.1 y.2) < sliceSort1 F y + ε by
        change sliceSort1 F y < sliceSort1 F y + ε
        linarith)
  obtain ⟨lx, ux, hxlu, hxeq⟩ := slice_fiber_interval hc ht hx.2 hcx.1
  obtain ⟨ly, uy, hylu, hyeq⟩ := slice_fiber_interval hc ht hy.2 hcy.1
  have hxlen : x.1 ≤ ux - lx := by
    have h := hcx.2
    rw [hxeq, Real.volume_Icc, ENNReal.toReal_ofReal (sub_nonneg.mpr hxlu)] at h
    exact h
  have hylen : y.1 ≤ uy - ly := by
    have h := hcy.2
    rw [hyeq, Real.volume_Icc, ENNReal.toReal_ofReal (sub_nonneg.mpr hylu)] at h
    exact h
  let lo := a * lx + b * ly
  let hi := a * ux + b * uy
  have hlohi : lo ≤ hi := add_le_add (mul_le_mul_of_nonneg_left hxlu ha)
    (mul_le_mul_of_nonneg_left hylu hb)
  have hend : ∀ l ∈ Icc lx ux, ∀ u ∈ Icc ly uy,
      a * l + b * u ∈ sliceFiber F (a * x.2 + b * y.2) (a * cx + b * cy) := by
    intro l hl u hu
    rw [← hxeq] at hl
    rw [← hyeq] at hu
    exact sliceSort1_minkowski_fiber_inclusion hc hx.2 hy.2 ha hb hab hl hu
  have hlo := hend lx ⟨le_rfl, hxlu⟩ ly ⟨le_rfl, hylu⟩
  have hhi := hend ux ⟨hxlu, le_rfl⟩ uy ⟨hylu, le_rfl⟩
  obtain ⟨l, u, _, heq⟩ := slice_fiber_interval hc ht
    (show a * x.2 + b * y.2 ∈ unitInterval from convex_Icc _ _ hx.2 hy.2 ha hb hab) ⟨lo, hlo⟩
  rw [heq] at hlo hhi
  have hsub : Icc lo hi ⊆ sliceFiber F (a * x.2 + b * y.2) (a * cx + b * cy) := by
    rw [heq]
    exact Icc_subset_Icc hlo.1 hhi.2
  have hlev : a * cx + b * cy ∈ sliceLevels F (a * x.1 + b * y.1) (a * x.2 + b * y.2) :=
    ⟨⟨lo, hsub ⟨le_rfl, hlohi⟩⟩, (show a * x.1 + b * y.1 ≤ hi - lo by
      dsimp [hi, lo]
      nlinarith [mul_le_mul_of_nonneg_left hxlen ha, mul_le_mul_of_nonneg_left hylen hb]).trans
        (slice_fiber_length_mono hlohi hsub)⟩
  have hxy := slice_sort_le ht (convex_Icc _ _ hx.2 hy.2 ha hb hab) hlev
  change sliceSort1 F (a * x.1 + b * y.1, a * x.2 + b * y.2) ≤
    a * sliceSort1 F x + b * sliceSort1 F y + ε
  exact hxy.trans (by
    nlinarith [mul_le_mul_of_nonneg_left hcxlt.le ha,
      mul_le_mul_of_nonneg_left hcylt.le hb])

/-- Sorting preserves a zero obstacle by the nonempty-fiber convention at both endpoints. -/
theorem sliceSort1_nonneg {F : ℝ × ℝ → ℝ} (ht : ContinuousOn F unitClosedSquare)
    (hF : ∀ x ∈ unitClosedSquare, 0 ≤ F x) {x : ℝ × ℝ} (hx : x ∈ unitClosedSquare) :
    0 ≤ sliceSort1 F x := by
  apply le_csInf (slice_levels_nonempty ht hx.1 hx.2)
  intro c hc
  obtain ⟨u, hu, huc⟩ := hc.1
  exact (hF (u, x.2) ⟨hu, hx.2⟩).trans huc

private theorem slice_sort_mono {F : ℝ × ℝ → ℝ} (ht : ContinuousOn F unitClosedSquare)
    {s t z : ℝ} (ht₁ : t ∈ unitInterval) (hz : z ∈ unitInterval) (hst : s ≤ t) :
    sliceSort1 F (s, z) ≤ sliceSort1 F (t, z) :=
  sliceSort1_mono (slice_levels_nonempty ht ht₁ hz) (slice_levels_bdd ht hz) hst

private theorem slice_sort_axial_le {F : ℝ × ℝ → ℝ} {L : ℝ}
    (hc : ConvexOn ℝ unitClosedSquare F) (ht : ContinuousOn F unitClosedSquare)
    {s t z : ℝ} (hs : s ∈ unitInterval) (ht₁ : t ∈ unitInterval) (hz : z ∈ unitInterval)
    (hst : s ≤ t)
    (hLip : ∀ x ∈ unitInterval, ∀ y ∈ unitInterval, |F (x, z) - F (y, z)| ≤ L * |x - y|) :
    sliceSort1 F (t, z) ≤ sliceSort1 F (s, z) + L * (t - s) := by
  apply le_of_forall_pos_le_add
  intro ε hε
  obtain ⟨c, hclev, hclt⟩ := exists_lt_of_csInf_lt (slice_levels_nonempty ht hs hz)
    (show sInf (sliceLevels F s z) < sliceSort1 F (s, z) + ε by
      change sliceSort1 F (s, z) < sliceSort1 F (s, z) + ε
      linarith)
  obtain ⟨l, u, hlu, heq⟩ := slice_fiber_interval hc ht hz hclev.1
  have hl : l ∈ sliceFiber F z c := by rw [heq]; exact ⟨le_rfl, hlu⟩
  have hu : u ∈ sliceFiber F z c := by rw [heq]; exact ⟨hlu, le_rfl⟩
  have hlen : s ≤ u - l := by
    have h := hclev.2
    rwa [heq, Real.volume_Icc, ENNReal.toReal_ofReal (sub_nonneg.mpr hlu)] at h
  let δ := t - s
  have hδ : 0 ≤ δ := sub_nonneg.mpr hst
  let lo := max 0 (l - δ)
  let hi := min 1 (u + δ)
  have hlo : lo ≤ l := max_le hl.1.1 (sub_le_self _ hδ)
  have hhi : u ≤ hi := le_min hu.1.2 (le_add_of_nonneg_right hδ)
  have hsub : Icc lo hi ⊆ sliceFiber F z (c + L * δ) := by
    intro x hx
    have hxI : x ∈ unitInterval :=
      ⟨(le_max_left _ _).trans hx.1, hx.2.trans (min_le_left _ _)⟩
    let y := min u (max l x)
    have hyI : y ∈ Icc l u := ⟨le_min hlu (le_max_left _ _), min_le_left _ _⟩
    have hy : y ∈ sliceFiber F z c := by rwa [heq]
    have hxd : |x - y| ≤ δ := by
      have hlow : l - δ ≤ x := (le_max_right _ _).trans hx.1
      have hupp : x ≤ u + δ := hx.2.trans (min_le_right _ _)
      apply abs_le.mpr
      constructor
      · have hyx : y ≤ x + δ := (min_le_right _ _).trans
          (max_le (by linarith) (le_add_of_nonneg_right hδ))
        linarith
      · have hxy : x - δ ≤ y := le_min (by linarith)
          ((sub_le_self _ hδ).trans (le_max_right _ _))
        linarith
    have hL : 0 ≤ L := by
      have h := (abs_nonneg _).trans
        (hLip 0 ⟨le_rfl, zero_le_one⟩ 1 ⟨zero_le_one, le_rfl⟩)
      simpa using h
    have hbound := (le_abs_self _).trans ((hLip x hxI y hy.1).trans
      (mul_le_mul_of_nonneg_left hxd hL))
    exact ⟨hxI, by linarith [hy.2]⟩
  have hlength : t ≤ hi - lo := by
    have hl0 : 0 ≤ l := hl.1.1
    have hu1 : u ≤ 1 := hu.1.2
    have ht2 : t ≤ 1 := ht₁.2
    dsimp only [lo, hi, δ] at *
    rw [le_sub_iff_add_le, add_max]
    exact max_le (le_min (by linarith) (by linarith))
      (le_min (by linarith) (by linarith))
  exact (slice_sort_le ht hz ⟨⟨l, hsub ⟨hlo, hlu.trans hhi⟩⟩,
    hlength.trans (slice_fiber_length_mono (hlo.trans (hlu.trans hhi)) hsub)⟩).trans
    (by dsimp [δ]; linarith)

private theorem slice_sort_transverse_le {F : ℝ × ℝ → ℝ}
    (ht : ContinuousOn F unitClosedSquare) {s z z' C : ℝ}
    (hs : s ∈ unitInterval) (hz : z ∈ unitInterval) (hz' : z' ∈ unitInterval)
    (hF : ∀ u ∈ unitInterval, F (u, z') ≤ F (u, z) + C) :
    sliceSort1 F (s, z') ≤ sliceSort1 F (s, z) + C := by
  apply le_of_forall_pos_le_add
  intro ε hε
  obtain ⟨c, hc, hclt⟩ := exists_lt_of_csInf_lt (slice_levels_nonempty ht hs hz)
    (show sInf (sliceLevels F s z) < sliceSort1 F (s, z) + ε by
      change sliceSort1 F (s, z) < sliceSort1 F (s, z) + ε
      linarith)
  have hsub : sliceFiber F z c ⊆ sliceFiber F z' (c + C) :=
    fun u hu => ⟨hu.1, (hF u hu.1).trans (add_le_add_left hu.2 _)⟩
  have hunit : volume unitInterval ≠ ⊤ := by
    change volume (Icc (0 : ℝ) 1) ≠ ⊤
    rw [Real.volume_Icc]
    exact ENNReal.ofReal_ne_top
  have hfin : volume (sliceFiber F z' (c + C)) ≠ ⊤ :=
    ne_top_of_le_ne_top hunit (measure_mono (show sliceFiber F z' (c + C) ⊆ unitInterval
      from fun _ hu => hu.1))
  exact (slice_sort_le ht hz' ⟨hc.1.mono hsub,
    hc.2.trans (ENNReal.toReal_mono hfin (measure_mono hsub))⟩).trans (by linarith)

/-- The same coordinatewise Lipschitz bound holds after sorting. -/
theorem sliceSort1_lipschitzOnSquare {F : ℝ × ℝ → ℝ}
    (hc : ConvexOn ℝ unitClosedSquare F) (ht : ContinuousOn F unitClosedSquare)
    (hLip : IsLipschitzOnSquare F) : IsLipschitzOnSquare (sliceSort1 F) := by
  obtain ⟨L, hL, hF⟩ := hLip
  have hax (z : ℝ) (hz : z ∈ unitInterval) (s : ℝ) (hs : s ∈ unitInterval)
      (t : ℝ) (ht₁ : t ∈ unitInterval) (hst : s ≤ t) :
      |sliceSort1 F (s, z) - sliceSort1 F (t, z)| ≤ L * |s - t| := by
    rw [abs_of_nonpos (sub_nonpos.mpr (slice_sort_mono ht ht₁ hz hst)),
      abs_of_nonpos (sub_nonpos.mpr hst), neg_sub, neg_sub]
    have h := slice_sort_axial_le hc ht hs ht₁ hz hst (L := L) (by
      intro x hx y hy
      simpa using hF (x, z) ⟨hx, hz⟩ (y, z) ⟨hy, hz⟩)
    linarith
  have htr (s : ℝ) (hs : s ∈ unitInterval) (z : ℝ) (hz : z ∈ unitInterval)
      (z' : ℝ) (hz' : z' ∈ unitInterval) :
      sliceSort1 F (s, z') ≤ sliceSort1 F (s, z) + L * |z' - z| :=
    slice_sort_transverse_le ht hs hz hz' (fun u hu => by
      have h : |F (u, z') - F (u, z)| ≤ L * |z' - z| := by
        simpa using hF (u, z') ⟨hu, hz'⟩ (u, z) ⟨hu, hz⟩
      linarith [le_abs_self (F (u, z') - F (u, z))])
  refine ⟨L, hL, fun x hx y hy => ?_⟩
  have ha : |sliceSort1 F x - sliceSort1 F (y.1, x.2)| ≤ L * |x.1 - y.1| := by
    rcases le_total x.1 y.1 with h | h
    · exact hax x.2 hx.2 x.1 hx.1 y.1 hy.1 h
    · simpa only [abs_sub_comm] using hax x.2 hx.2 y.1 hy.1 x.1 hx.1 h
  have hb : |sliceSort1 F (y.1, x.2) - sliceSort1 F y| ≤ L * |x.2 - y.2| := by
    have h₁ := htr y.1 hy.1 x.2 hx.2 y.2 hy.2
    have h₂ := htr y.1 hy.1 y.2 hy.2 x.2 hx.2
    rw [abs_sub_comm y.2 x.2] at h₁
    exact abs_le.mpr ⟨by linarith, by linarith⟩
  calc
    _ ≤ |sliceSort1 F x - sliceSort1 F (y.1, x.2)| +
        |sliceSort1 F (y.1, x.2) - sliceSort1 F y| := abs_sub_le _ _ _
    _ ≤ _ := by linarith

private theorem lipschitzOnWith_of_coordinate_lipschitz {F : ℝ × ℝ → ℝ} {S : Set (ℝ × ℝ)}
    {L : ℝ} (hL : 0 ≤ L)
    (hF : ∀ x ∈ S, ∀ y ∈ S, |F x - F y| ≤ L * (|x.1 - y.1| + |x.2 - y.2|)) :
    LipschitzOnWith ⟨2 * L, by positivity⟩ F S := by
  apply LipschitzOnWith.of_dist_le_mul
  intro x hx y hy
  rw [Real.dist_eq, Prod.dist_eq, Real.dist_eq, Real.dist_eq]
  exact (hF x hx y hy).trans (by
    change _ ≤ (2 * L) * max |x.1 - y.1| |x.2 - y.2|
    nlinarith [mul_le_mul_of_nonneg_left (le_max_left |x.1 - y.1| |x.2 - y.2|) hL,
      mul_le_mul_of_nonneg_left (le_max_right |x.1 - y.1| |x.2 - y.2|) hL])

theorem sliceSort1_continuousOn {F : ℝ × ℝ → ℝ}
    (hc : ConvexOn ℝ unitClosedSquare F) (ht : ContinuousOn F unitClosedSquare)
    (hLip : IsLipschitzOnSquare F) : ContinuousOn (sliceSort1 F) unitClosedSquare := by
  obtain ⟨L, hL, hF⟩ := sliceSort1_lipschitzOnSquare hc ht hLip
  exact (lipschitzOnWith_of_coordinate_lipschitz hL hF).continuousOn

private theorem swap_convexOn {F : ℝ × ℝ → ℝ} (hc : ConvexOn ℝ unitClosedSquare F) :
    ConvexOn ℝ unitClosedSquare (F ∘ Prod.swap) :=
  ⟨hc.1, fun _ hx _ hy _ _ ha hb hab => hc.2 ⟨hx.2, hx.1⟩ ⟨hy.2, hy.1⟩ ha hb hab⟩

private theorem swap_continuousOn {F : ℝ × ℝ → ℝ} (ht : ContinuousOn F unitClosedSquare) :
    ContinuousOn (F ∘ Prod.swap) unitClosedSquare :=
  ht.comp (continuous_snd.prodMk continuous_fst).continuousOn (fun _ hx => ⟨hx.2, hx.1⟩)

private theorem swap_lipschitzOnSquare {F : ℝ × ℝ → ℝ} (hLip : IsLipschitzOnSquare F) :
    IsLipschitzOnSquare (F ∘ Prod.swap) := by
  obtain ⟨L, hL, hF⟩ := hLip
  exact ⟨L, hL, fun x hx y hy => by
    simpa only [Function.comp_apply, Prod.fst_swap, Prod.snd_swap,
      add_comm |x.2 - y.2| |x.1 - y.1|] using hF x.swap ⟨hx.2, hx.1⟩ y.swap ⟨hy.2, hy.1⟩⟩

theorem sliceSort2_convexOn {F : ℝ × ℝ → ℝ} (hc : ConvexOn ℝ unitClosedSquare F)
    (ht : ContinuousOn F unitClosedSquare) : ConvexOn ℝ unitClosedSquare (sliceSort2 F) :=
  swap_convexOn (sliceSort1_convexOn (swap_convexOn hc) (swap_continuousOn ht))

theorem sliceSort2_lipschitzOnSquare {F : ℝ × ℝ → ℝ} (hc : ConvexOn ℝ unitClosedSquare F)
    (ht : ContinuousOn F unitClosedSquare) (hLip : IsLipschitzOnSquare F) :
    IsLipschitzOnSquare (sliceSort2 F) :=
  swap_lipschitzOnSquare
    (sliceSort1_lipschitzOnSquare (swap_convexOn hc) (swap_continuousOn ht) (swap_lipschitzOnSquare hLip))

theorem sliceSort2_continuousOn {F : ℝ × ℝ → ℝ} (hc : ConvexOn ℝ unitClosedSquare F)
    (ht : ContinuousOn F unitClosedSquare) (hLip : IsLipschitzOnSquare F) :
    ContinuousOn (sliceSort2 F) unitClosedSquare :=
  swap_continuousOn
    (sliceSort1_continuousOn (swap_convexOn hc) (swap_continuousOn ht) (swap_lipschitzOnSquare hLip))

theorem sliceSort2_nonneg {F : ℝ × ℝ → ℝ} (ht : ContinuousOn F unitClosedSquare)
    (hF : ∀ x ∈ unitClosedSquare, 0 ≤ F x) {x : ℝ × ℝ} (hx : x ∈ unitClosedSquare) :
    0 ≤ sliceSort2 F x :=
  sliceSort1_nonneg (swap_continuousOn ht) (fun y hy => hF y.swap ⟨hy.2, hy.1⟩) ⟨hx.2, hx.1⟩

private theorem euclidean_dist_sq (x y : ℝ × ℝ) :
    dist (WithLp.toLp 2 x) (WithLp.toLp 2 y) ^ 2 =
      sqNorm2D (x.1 - y.1, x.2 - y.2) := by
  rw [dist_eq_norm, ← WithLp.toLp_sub, WithLp.prod_norm_eq_of_L2]
  rw [Real.sq_sqrt (by positivity)]
  simp [sqNorm2D, Real.norm_eq_abs, sq_abs]

/-- The open-ball supremum of the support error is attained on the Euclidean sphere. -/
theorem exists_sphere_maximizer_of_support
    {W : ℝ × ℝ → ℝ} (hc : ConvexOn ℝ reflectedSquare W)
    (ht : ContinuousOn W reflectedSquare) {x₀ p : ℝ × ℝ}
    (hp : IsSubgrad2D reflectedSquare W x₀ p) {d r : ℝ}
    (hr : 0 < r) (hrd : r < d)
    (hBall : ∀ y : ℝ × ℝ, sqNorm2D (y.1 - x₀.1, y.2 - x₀.2) < d ^ 2 →
      y ∈ reflectedSquare) :
    let P := fun y : ℝ × ℝ => W x₀ + p.1 * (y.1 - x₀.1) + p.2 * (y.2 - x₀.2)
    let h := sSup {val : ℝ | ∃ y ∈ reflectedSquare,
      sqNorm2D (y.1 - x₀.1, y.2 - x₀.2) < r ^ 2 ∧ val = W y - P y}
    ∃ n : ℝ × ℝ, sqNorm2D n = 1 ∧
      W (x₀.1 + r * n.1, x₀.2 + r * n.2) - P (x₀.1 + r * n.1, x₀.2 + r * n.2) = h ∧
      ∀ y : ℝ × ℝ, sqNorm2D (y.1 - x₀.1, y.2 - x₀.2) ≤ r ^ 2 → W y - P y ≤ h := by
  intro P h
  let f := fun y => W y - P y
  let e := (WithLp.homeomorphProd 2 ℝ ℝ).symm
  let B := e ⁻¹' Metric.ball (e x₀) r
  let K := e ⁻¹' Metric.closedBall (e x₀) r
  let T := e ⁻¹' Metric.sphere (e x₀) r
  have hmetric (y : ℝ × ℝ) :
      dist (e y) (e x₀) ^ 2 = sqNorm2D (y.1 - x₀.1, y.2 - x₀.2) :=
    euclidean_dist_sq y x₀
  have hB (y) : y ∈ B ↔ sqNorm2D (y.1 - x₀.1, y.2 - x₀.2) < r ^ 2 := by
    change dist (e y) (e x₀) < r ↔ _
    rw [← hmetric]
    constructor <;> intro hy <;> nlinarith [dist_nonneg (x := e y) (y := e x₀)]
  have hK (y) : y ∈ K ↔ sqNorm2D (y.1 - x₀.1, y.2 - x₀.2) ≤ r ^ 2 := by
    change dist (e y) (e x₀) ≤ r ↔ _
    rw [← hmetric]
    constructor <;> intro hy <;> nlinarith [dist_nonneg (x := e y) (y := e x₀)]
  have hT (y) : y ∈ T ↔ sqNorm2D (y.1 - x₀.1, y.2 - x₀.2) = r ^ 2 := by
    change dist (e y) (e x₀) = r ↔ _
    rw [← hmetric]
    constructor <;> intro hy <;> nlinarith [dist_nonneg (x := e y) (y := e x₀)]
  have hKT : T ⊆ K := fun y hy => (hK y).mpr ((hT y).mp hy).le
  have hKD : K ⊆ reflectedSquare := fun y hy => hBall y (by
    have := (hK y).mp hy
    nlinarith)
  have hBK : B ⊆ K := fun y hy => (hK y).mpr ((hB y).mp hy).le
  have hTc : IsCompact T := by
    change IsCompact (e ⁻¹' Metric.sphere (e x₀) r)
    rw [← e.image_symm]
    exact (isCompact_sphere _ _).image e.symm.continuous
  have hTne : T.Nonempty := ⟨(x₀.1 + r, x₀.2), (hT _).mpr (by simp [sqNorm2D])⟩
  have hPc : Continuous P := by dsimp [P]; fun_prop
  have hfc : ContinuousOn f reflectedSquare := ht.sub hPc.continuousOn
  obtain ⟨xₛ, hxₛ, hmax⟩ := hTc.exists_isMaxOn hTne (hfc.mono (hKT.trans hKD))
  let n := ((xₛ.1 - x₀.1) / r, (xₛ.2 - x₀.2) / r)
  have hn : sqNorm2D n = 1 := by
    have hs := (hT xₛ).mp hxₛ
    dsimp [n, sqNorm2D] at *
    field_simp
    linarith
  have hxs_eq : (x₀.1 + r * n.1, x₀.2 + r * n.2) = xₛ := by
    ext <;> dsimp [n] <;> field_simp <;> ring
  have hₛ0 : 0 ≤ f xₛ := sub_nonneg.mpr (hp.2 xₛ (hKD (hKT hxₛ)))
  have hmaxK : ∀ y ∈ K, f y ≤ f xₛ := by
    intro y hy
    by_cases hy₀ : y = x₀
    · rw [hy₀]
      simpa [f, P] using hₛ0
    let t := dist (e y) (e x₀)
    have ht₀ : 0 < t := dist_pos.mpr (fun he => hy₀ (e.injective he))
    have htr : t ≤ r := hy
    let z := (x₀.1 + (r / t) * (y.1 - x₀.1), x₀.2 + (r / t) * (y.2 - x₀.2))
    have hz : z ∈ T := (hT _).mpr (by
      have hs := hmetric y
      change t ^ 2 = _ at hs
      dsimp [z, sqNorm2D] at hs ⊢
      field_simp
      linear_combination -r ^ 2 * hs)
    let a := 1 - t / r
    let b := t / r
    have hb : 0 ≤ b := div_nonneg ht₀.le hr.le
    have ha : 0 ≤ a := sub_nonneg.mpr ((div_le_one hr).mpr htr)
    have hab : a + b = 1 := by dsimp [a, b]; ring
    have hy_eq : a • x₀ + b • z = y := by
      ext <;> simp only [Prod.fst_add, Prod.snd_add] <;>
        dsimp [a, b, z] <;> field_simp <;> ring
    have hc₁ := hc.2 hp.1 (hKD (hKT hz)) ha hb hab
    rw [hy_eq] at hc₁
    have hp₁ : P y = a * P x₀ + b * P z := by
      have h₁ := congrArg Prod.fst hy_eq
      have h₂ := congrArg Prod.snd hy_eq
      change a * x₀.1 + b * z.1 = y.1 at h₁
      change a * x₀.2 + b * z.2 = y.2 at h₂
      dsimp [P]
      linear_combination -p.1 * h₁ - p.2 * h₂ - (W x₀ - p.1 * x₀.1 - p.2 * x₀.2) * hab
    have hp₀ : P x₀ = W x₀ := by simp [P]
    have hfy : f y ≤ b * f z := by
      change W y - P y ≤ b * (W z - P z)
      rw [hp₀] at hp₁
      simpa only [smul_eq_mul] using (show W y - P y ≤ b * (W z - P z) by
        simp only [smul_eq_mul] at hc₁
        linarith)
    have hb₁ : b ≤ 1 := by linarith
    exact hfy.trans ((mul_le_mul_of_nonneg_left (hmax hz) hb).trans (by nlinarith))
  have hne : {val : ℝ | ∃ y ∈ reflectedSquare,
      sqNorm2D (y.1 - x₀.1, y.2 - x₀.2) < r ^ 2 ∧ val = f y}.Nonempty :=
    ⟨f x₀, x₀, hp.1, by simpa [sqNorm2D] using sq_pos_of_pos hr, rfl⟩
  have hub : ∀ val ∈ {val : ℝ | ∃ y ∈ reflectedSquare,
      sqNorm2D (y.1 - x₀.1, y.2 - x₀.2) < r ^ 2 ∧ val = f y}, val ≤ f xₛ := by
    rintro _ ⟨y, _, hy, rfl⟩
    exact hmaxK y (hBK ((hB y).mpr hy))
  have hh₁ : h ≤ f xₛ := csSup_le hne hub
  have hKc : IsClosed K := Metric.isClosed_closedBall.preimage e.continuous
  have hclosed : IsClosed (K ∩ f ⁻¹' Iic h) :=
    (hfc.mono hKD).preimage_isClosed_of_isClosed hKc isClosed_Iic
  have hsub : B ⊆ K ∩ f ⁻¹' Iic h := by
    intro y hy
    have hyK := hBK hy
    exact ⟨hyK, le_csSup ⟨f xₛ, hub⟩ ⟨y, hKD hyK, (hB y).mp hy, rfl⟩⟩
  have hclosure : closure B = K := by
    change closure (e ⁻¹' Metric.ball (e x₀) r) = _
    rw [← e.preimage_closure, closure_ball _ hr.ne']
  have hh₂ : f xₛ ≤ h :=
    (closure_minimal hsub hclosed (hclosure.symm ▸ hKT hxₛ)).2
  refine ⟨n, hn, ?_, fun y hy => (hmaxK y ((hK y).mpr hy)).trans hh₂⟩
  rw [hxs_eq]
  exact le_antisymm hh₂ hh₁

/-- The increasing quantile of a single function on the unit interval. -/
noncomputable def unitIncreasingQuantile (g : ℝ → ℝ) (s : ℝ) : ℝ :=
  sliceSort1 (fun x => g x.1) (s, 0)

/-- The one-variable rearrangement inputs. The two-function inequality is the
Hardy–Littlewood consequence used for transverse difference quotients. -/
structure Classical1DPolyaSzegoDirichlet : Prop where
  hDirichlet : ∀ (g : ℝ → ℝ) (L : ℝ≥0), LipschitzOnWith L g unitInterval →
    (∫ s in Ioo (0 : ℝ) 1, (deriv (unitIncreasingQuantile g) s) ^ 2) ≤
      ∫ s in Ioo (0 : ℝ) 1, (deriv g s) ^ 2
  hIntegral : ∀ (g ψ : ℝ → ℝ) (L : ℝ≥0), LipschitzOnWith L g unitInterval → Continuous ψ →
    (∫ s in Ioo (0 : ℝ) 1, ψ (unitIncreasingQuantile g s)) =
      ∫ s in Ioo (0 : ℝ) 1, ψ (g s)
  hL2 : ∀ (g k : ℝ → ℝ) (L K : ℝ≥0), LipschitzOnWith L g unitInterval →
    LipschitzOnWith K k unitInterval →
    (∫ s in Ioo (0 : ℝ) 1, (unitIncreasingQuantile g s - unitIncreasingQuantile k s) ^ 2) ≤
      ∫ s in Ioo (0 : ℝ) 1, (g s - k s) ^ 2

private theorem unit_slice_lipschitz {F : ℝ × ℝ → ℝ} {L : ℝ≥0}
    (hF : LipschitzOnWith L F unitClosedSquare) {z : ℝ} (hz : z ∈ unitInterval) :
    LipschitzOnWith L (fun s : ℝ => F (s, z)) unitInterval := by
  apply LipschitzOnWith.of_dist_le_mul
  intro x hx y hy
  simpa [Prod.dist_eq] using hF.dist_le_mul (x, z) ⟨hx, hz⟩ (y, z) ⟨hy, hz⟩

private theorem slice_sort_left_endpoint {F : ℝ × ℝ → ℝ}
    (ht : ContinuousOn F unitClosedSquare) {s z : ℝ} (hs : s ∈ unitInterval)
    (hz : z ∈ unitInterval) : sliceSort1 F (0, z) ≤ F (s, z) :=
  slice_sort_le ht hz ⟨⟨s, hs, le_rfl⟩, ENNReal.toReal_nonneg⟩

private theorem slice_sort_right_endpoint {F : ℝ × ℝ → ℝ}
    (hc : ConvexOn ℝ unitClosedSquare F) (ht : ContinuousOn F unitClosedSquare)
    {s z : ℝ} (hs : s ∈ unitInterval) (hz : z ∈ unitInterval) : F (s, z) ≤ sliceSort1 F (1, z) := by
  apply le_csInf (slice_levels_nonempty ht ⟨zero_le_one, le_rfl⟩ hz)
  intro c hc'
  obtain ⟨l, u, hlu, heq⟩ := slice_fiber_interval hc ht hz hc'.1
  have hl : 0 ≤ l := ((show l ∈ sliceFiber F z c by rw [heq]; exact ⟨le_rfl, hlu⟩).1).1
  have hu : u ≤ 1 := ((show u ∈ sliceFiber F z c by rw [heq]; exact ⟨hlu, le_rfl⟩).1).2
  have h := hc'.2
  rw [heq, Real.volume_Icc, ENNReal.toReal_ofReal (sub_nonneg.mpr hlu)] at h
  have hmem : s ∈ sliceFiber F z c := by
    rw [heq]
    exact ⟨by linarith [hs.1], by linarith [hs.2]⟩
  exact hmem.2

private theorem unit_slice_flux {g : ℝ → ℝ} {L : ℝ≥0}
    (hg : LipschitzOnWith L g unitInterval) (c : ℝ) :
    (∫ s in Ioo (0 : ℝ) 1, (c + s) * deriv g s) =
      (c + 1) * g 1 - c * g 0 - ∫ s in Ioo (0 : ℝ) 1, g s := by
  have hg' : AbsolutelyContinuousOnInterval g 0 1 :=
    (show LipschitzOnWith L g (uIcc 0 1) by rwa [uIcc_of_le zero_le_one]).absolutelyContinuousOnInterval
  have hc : LipschitzWith 1 (fun s : ℝ => c + s) := by
    apply LipschitzWith.of_dist_le_mul
    simp
  have h := hc.lipschitzOnWith.absolutelyContinuousOnInterval.integral_mul_deriv_eq_deriv_mul hg'
  have hd : ∀ s : ℝ, deriv (fun t : ℝ => c + t) s = 1 :=
    fun s => ((hasDerivAt_id s).const_add c).deriv
  simp only [hd, one_mul, add_zero] at h
  rw [intervalIntegral.integral_of_le zero_le_one, intervalIntegral.integral_of_le zero_le_one] at h
  rw [integral_Ioc_eq_integral_Ioo, integral_Ioc_eq_integral_Ioo] at h
  exact h

/-- Sorting improves the axial linear gradient term, including the two endpoint terms. -/
theorem sliceSort1_axial_flux_le {F : ℝ × ℝ → ℝ} {L : ℝ≥0}
    (hPS : Classical1DPolyaSzegoDirichlet) (hc : ConvexOn ℝ unitClosedSquare F)
    (ht : ContinuousOn F unitClosedSquare) (hF : LipschitzOnWith L F unitClosedSquare)
    (hLip : IsLipschitzOnSquare F) {z c : ℝ} (hz : z ∈ unitInterval) (hc₀ : 0 ≤ c) :
    (∫ s in Ioo (0 : ℝ) 1, (c + s) * deriv (fun u => F (u, z)) s) ≤
      ∫ s in Ioo (0 : ℝ) 1, (c + s) * deriv (fun u => sliceSort1 F (u, z)) s := by
  obtain ⟨K, hK, hKlip⟩ := sliceSort1_lipschitzOnSquare hc ht hLip
  have hsorted := unit_slice_lipschitz (lipschitzOnWith_of_coordinate_lipschitz hK hKlip) hz
  have hg := unit_slice_lipschitz hF hz
  have hm := hPS.hIntegral (fun s => F (s, z)) id L hg continuous_id
  change (∫ s in Ioo (0 : ℝ) 1, sliceSort1 F (s, z)) = ∫ s in Ioo (0 : ℝ) 1, F (s, z) at hm
  rw [unit_slice_flux hg, unit_slice_flux hsorted, hm]
  have h₀ := mul_le_mul_of_nonneg_left
    (slice_sort_left_endpoint ht ⟨le_rfl, zero_le_one⟩ hz) hc₀
  have h₁ := mul_le_mul_of_nonneg_left
    (slice_sort_right_endpoint hc ht ⟨zero_le_one, le_rfl⟩ hz) (show 0 ≤ c + 1 by positivity)
  linarith

private theorem ae_differentiableAt_on_open {F : ℝ × ℝ → ℝ} {L : ℝ≥0} {D : Set (ℝ × ℝ)}
    (hD : IsOpen D) (hF : LipschitzOnWith L F D) :
    ∀ᵐ x ∂(volume.restrict D), DifferentiableAt ℝ F x := by
  have hhaar : (volume : Measure (ℝ × ℝ)).IsAddHaarMeasure :=
    MeasureTheory.Measure.prod.instIsAddHaarMeasure (volume : Measure ℝ) (volume : Measure ℝ)
  filter_upwards [hF.ae_differentiableWithinAt (μ := volume) hD.measurableSet, ae_restrict_mem hD.measurableSet]
    with x hx hxD
  exact hx.differentiableAt (hD.mem_nhds hxD)

private abbrev openInterval (b c : ℝ) := Ioo b c
private abbrev openBox (b c : ℝ) := openInterval b c ×ˢ openInterval b c
private abbrev closedBox (b c : ℝ) := Icc b c ×ˢ Icc b c

private theorem openBox_subset_closedBox (b c : ℝ) : openBox b c ⊆ closedBox b c :=
  prod_mono Ioo_subset_Icc_self Ioo_subset_Icc_self

private theorem openBox_finite (b c : ℝ) : IsFiniteMeasure (volume.restrict (openBox b c)) :=
  isFiniteMeasure_restrict.mpr
    (ne_top_of_le_ne_top (isCompact_Icc.prod isCompact_Icc).measure_lt_top.ne
      (measure_mono (openBox_subset_closedBox b c)))

private theorem measurable_eval_fderiv (F : ℝ × ℝ → ℝ) (e : ℝ × ℝ) :
    Measurable (fun x => fderiv ℝ F x e) :=
  (ContinuousLinearMap.apply ℝ ℝ e).continuous.measurable.comp (measurable_fderiv ℝ F)

private theorem grad_abs_le_on_box {F : ℝ × ℝ → ℝ} {b c : ℝ} {L : ℝ≥0}
    (hF : LipschitzOnWith L F (closedBox b c)) {x : ℝ × ℝ} (hx : x ∈ openBox b c)
    (e : ℝ × ℝ) (he : ‖e‖ ≤ 1) : |fderiv ℝ F x e| ≤ L := by
  have hn := norm_fderiv_le_of_lipschitzOn ℝ ((isOpen_Ioo.prod isOpen_Ioo).mem_nhds hx)
    (hF.mono (openBox_subset_closedBox b c))
  rw [← Real.norm_eq_abs]
  exact ((fderiv ℝ F x).le_opNorm e).trans (by
    simpa only [mul_one] using mul_le_mul hn he (norm_nonneg _) L.coe_nonneg)

private theorem openBox_integrable_data {F : ℝ × ℝ → ℝ} {b c : ℝ} {L : ℝ≥0}
    (hF : LipschitzOnWith L F (closedBox b c))
    {H : (ℝ × ℝ) × (ℝ × (ℝ × ℝ)) → ℝ} (hH : Continuous H) :
    IntegrableOn (fun x => H (x, F x, grad2D F x)) (openBox b c) volume := by
  let _ := openBox_finite b c
  obtain ⟨g, hg, hFg⟩ := hF.extend_real
  have hgrad : Measurable (grad2D F) :=
    (measurable_eval_fderiv F (1, 0)).prodMk (measurable_eval_fderiv F (0, 1))
  have hmeas : AEStronglyMeasurable (fun x => H (x, F x, grad2D F x))
      (volume.restrict (openBox b c)) := by
    apply (hH.measurable.comp (measurable_id.prodMk
      (hg.continuous.measurable.prodMk hgrad))).aestronglyMeasurable.congr
    filter_upwards [ae_restrict_mem (μ := volume) (isOpen_Ioo.prod isOpen_Ioo).measurableSet]
      with x hx
    rw [hFg (openBox_subset_closedBox b c hx)]
    rfl
  let T := closedBox b c ×ˢ (g '' closedBox b c) ×ˢ (Icc (-(L : ℝ)) L ×ˢ Icc (-(L : ℝ)) L)
  have hcT : IsCompact T := by
    have hK : IsCompact (closedBox b c) := isCompact_Icc.prod isCompact_Icc
    exact hK.prod ((hK.image hg.continuous).prod (isCompact_Icc.prod isCompact_Icc))
  obtain ⟨C, hC⟩ := (hcT.image hH.norm).bddAbove
  apply Integrable.of_bound hmeas C
  filter_upwards [ae_restrict_mem (μ := volume) (isOpen_Ioo.prod isOpen_Ioo).measurableSet]
    with x hx
  have hx' := openBox_subset_closedBox b c hx
  have hg₁ := grad_abs_le_on_box hF hx (1, 0) (by simp [Prod.norm_def])
  have hg₂ := grad_abs_le_on_box hF hx (0, 1) (by simp [Prod.norm_def])
  exact hC ⟨(x, F x, grad2D F x), ⟨hx', ⟨x, hx', (hFg hx').symm⟩,
    abs_le.mp hg₁, abs_le.mp hg₂⟩, rfl⟩

private theorem rc_integrable_of_lipschitz {F : ℝ × ℝ → ℝ} {b c : ℝ} {L : ℝ≥0}
    (hF : LipschitzOnWith L F (closedBox b c)) (a : ℝ) :
    IntegrableOn (rcIntegrand a F) (openBox b c) volume :=
  openBox_integrable_data hF (H := fun t =>
    (1 / 2) * ((t.2.2.1 - (a + t.1.1)) ^ 2 + (t.2.2.2 - (a + t.1.2)) ^ 2) + t.2.1)
    (by fun_prop)

private theorem openBox_restrict_prod (b c : ℝ) :
    volume.restrict (openBox b c) = (volume.restrict (openInterval b c)).prod
      (volume.restrict (openInterval b c)) := (Measure.prod_restrict _ _).symm

private theorem slice_fderiv_fst {F : ℝ × ℝ → ℝ} {s z : ℝ}
    (h : DifferentiableAt ℝ F (s, z)) :
    deriv (fun u => F (u, z)) s = (grad2D F (s, z)).1 :=
  (h.hasFDerivAt.comp_hasDerivAt s ((hasDerivAt_id s).prodMk (hasDerivAt_const s z))).deriv

private theorem slice_fderiv_snd {F : ℝ × ℝ → ℝ} {s z : ℝ}
    (h : DifferentiableAt ℝ F (s, z)) :
    deriv (fun u => F (s, u)) z = (grad2D F (s, z)).2 :=
  (h.hasFDerivAt.comp_hasDerivAt z ((hasDerivAt_const z s).prodMk (hasDerivAt_id z))).deriv

private theorem unit_box_integral_snd {F : ℝ × ℝ → ℝ} {L : ℝ≥0}
    (hF : LipschitzOnWith L F unitClosedSquare) {H : ℝ → ℝ → ℝ}
    (hi : IntegrableOn (fun x => H x.2 (grad2D F x).2) unitOpenSquare volume) :
    (∫ x in unitOpenSquare, H x.2 (grad2D F x).2) =
      ∫ s in Ioo (0 : ℝ) 1, ∫ z in Ioo (0 : ℝ) 1, H z (deriv (fun u => F (s, u)) z) := by
  have hd := ae_differentiableAt_on_open (D := unitOpenSquare) (isOpen_Ioo.prod isOpen_Ioo)
    (hF.mono (openBox_subset_closedBox 0 1))
  unfold IntegrableOn at hi
  rw [show volume.restrict unitOpenSquare = _ from openBox_restrict_prod 0 1] at hi hd ⊢
  rw [integral_prod _ hi]
  apply integral_congr_ae
  filter_upwards [Measure.ae_ae_of_ae_prod hd] with s hs
  apply integral_congr_ae
  filter_upwards [hs] with z hz
  rw [slice_fderiv_snd hz]

private theorem integral_mono_fubini_fst {F G : ℝ × ℝ → ℝ} {L K : ℝ≥0}
    (hF : LipschitzOnWith L F unitClosedSquare) (hG : LipschitzOnWith K G unitClosedSquare)
    {H : ℝ → ℝ → ℝ} (hH : Continuous (fun x : ℝ × ℝ => H x.1 x.2))
    (h : ∀ z ∈ Ioo (0 : ℝ) 1,
      (∫ s in Ioo (0 : ℝ) 1, H s (deriv (fun u => F (u, z)) s)) ≤
        ∫ s in Ioo (0 : ℝ) 1, H s (deriv (fun u => G (u, z)) s)) :
    (∫ x in unitOpenSquare, H x.1 (grad2D F x).1) ≤
      ∫ x in unitOpenSquare, H x.1 (grad2D G x).1 := by
  have hIF : IntegrableOn (fun x => H x.1 (grad2D F x).1) unitOpenSquare volume :=
    openBox_integrable_data hF (H := fun t => H t.1.1 t.2.2.1)
      (hH.comp (continuous_fst.fst.prodMk continuous_snd.snd.fst))
  have hIG : IntegrableOn (fun x => H x.1 (grad2D G x).1) unitOpenSquare volume :=
    openBox_integrable_data hG (H := fun t => H t.1.1 t.2.2.1)
      (hH.comp (continuous_fst.fst.prodMk continuous_snd.snd.fst))
  unfold IntegrableOn at hIF hIG
  rw [show volume.restrict unitOpenSquare = _ from openBox_restrict_prod 0 1] at hIF hIG ⊢
  rw [integral_prod_symm _ hIF, integral_prod_symm _ hIG]
  apply integral_mono_ae hIF.integral_prod_right hIG.integral_prod_right
  have gather {V : ℝ × ℝ → ℝ} {C : ℝ≥0} (hV : LipschitzOnWith C V unitClosedSquare) :
      ∀ᵐ z ∂(volume.restrict (Ioo (0 : ℝ) 1)),
        (∫ s in Ioo (0 : ℝ) 1, H s (grad2D V (s, z)).1) =
          ∫ s in Ioo (0 : ℝ) 1, H s (deriv (fun u => V (u, z)) s) := by
    have hd := ae_differentiableAt_on_open (D := unitOpenSquare) (isOpen_Ioo.prod isOpen_Ioo)
      (hV.mono (openBox_subset_closedBox 0 1))
    rw [show volume.restrict unitOpenSquare = _ from openBox_restrict_prod 0 1] at hd
    have hswap := Measure.measurePreserving_swap
      (μ := volume.restrict (Ioo (0 : ℝ) 1)) (ν := volume.restrict (Ioo (0 : ℝ) 1))
    filter_upwards [Measure.ae_ae_of_ae_prod (hswap.quasiMeasurePreserving.ae hd)] with z hz
    exact integral_congr_ae (hz.mono fun s hs => congrArg (H s) (slice_fderiv_fst hs).symm)
  filter_upwards [gather hF, gather hG, ae_restrict_mem (μ := volume) isOpen_Ioo.measurableSet]
    with z hzF hzG hz
  rw [hzF, hzG]
  exact h z hz

private noncomputable def transverseQuotient (F : ℝ × ℝ → ℝ) (t : ℝ) (x : ℝ × ℝ) : ℝ :=
  (F (x.1, min 1 (x.2 + t)) - F x) / t

private theorem transverseQuotient_bounded {F : ℝ × ℝ → ℝ} {L : ℝ≥0}
    (hF : LipschitzOnWith L F unitClosedSquare) {t : ℝ} (ht : 0 < t) {x : ℝ × ℝ}
    (hx : x ∈ unitOpenSquare) :
    |transverseQuotient F t x| ≤ L := by
  let z := min 1 (x.2 + t)
  have hz₀ : x.2 ≤ z := le_min hx.2.2.le (by linarith)
  have hz₁ : z ≤ x.2 + t := min_le_right _ _
  have hz : (x.1, z) ∈ unitClosedSquare :=
    ⟨⟨hx.1.1.le, hx.1.2.le⟩, ⟨hx.2.1.le.trans hz₀, min_le_left _ _⟩⟩
  have h := hF.dist_le_mul (x.1, z) hz x (openBox_subset_closedBox 0 1 hx)
  rw [Real.dist_eq, Prod.dist_eq] at h
  simp only [dist_self, Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr hz₀),
    max_eq_right (sub_nonneg.mpr hz₀)] at h
  rw [transverseQuotient, abs_div, abs_of_pos ht, div_le_iff₀ ht]
  exact h.trans (mul_le_mul_of_nonneg_left (show z - x.2 ≤ t by linarith) L.coe_nonneg)

private theorem transverseQuotient_integrable {F : ℝ × ℝ → ℝ} {L : ℝ≥0}
    (hF : LipschitzOnWith L F unitClosedSquare) {t : ℝ} (ht : 0 < t) :
    IntegrableOn (fun x => transverseQuotient F t x ^ 2) unitOpenSquare volume := by
  let _ : IsFiniteMeasure (volume.restrict unitOpenSquare) := openBox_finite 0 1
  obtain ⟨g, hg, hFg⟩ := hF.extend_real
  have hmeas : AEStronglyMeasurable (fun x => transverseQuotient F t x ^ 2)
      (volume.restrict unitOpenSquare) := by
    have hc : Continuous (fun x => transverseQuotient g t x ^ 2) := by
      unfold transverseQuotient
      exact ((hg.continuous.comp (continuous_fst.prodMk
        (continuous_const.min (continuous_snd.add continuous_const)))).sub
          hg.continuous |>.div_const t).pow 2
    apply hc.aestronglyMeasurable.congr
    filter_upwards [ae_restrict_mem (μ := volume) (isOpen_Ioo.prod isOpen_Ioo).measurableSet]
      with x (hx : x ∈ unitOpenSquare)
    unfold transverseQuotient
    rw [hFg (openBox_subset_closedBox 0 1 hx), hFg (show
      (x.1, min 1 (x.2 + t)) ∈ unitClosedSquare from
        ⟨⟨hx.1.1.le, hx.1.2.le⟩, ⟨le_min zero_le_one (by linarith [hx.2.1]), min_le_left _ _⟩⟩)]
  apply Integrable.of_bound hmeas ((L : ℝ) ^ 2)
  filter_upwards [ae_restrict_mem (μ := volume) (isOpen_Ioo.prod isOpen_Ioo).measurableSet]
    with x (hx : x ∈ unitOpenSquare)
  rw [Real.norm_eq_abs, abs_pow]
  exact pow_le_pow_left₀ (abs_nonneg _) (transverseQuotient_bounded hF ht hx) _

private theorem transverseQuotient_tendsto {F : ℝ × ℝ → ℝ} {L : ℝ≥0}
    (hF : LipschitzOnWith L F unitClosedSquare) :
    Tendsto (fun t : ℝ => ∫ x in unitOpenSquare, transverseQuotient F t x ^ 2) (𝓝[>] 0)
      (𝓝 (∫ x in unitOpenSquare, (grad2D F x).2 ^ 2)) := by
  let _ : IsFiniteMeasure (volume.restrict unitOpenSquare) := openBox_finite 0 1
  have hpos : ∀ᶠ t : ℝ in 𝓝[>] 0, 0 < t := self_mem_nhdsWithin
  apply tendsto_integral_filter_of_dominated_convergence (fun _ => (L : ℝ) ^ 2)
  · exact hpos.mono fun _ ht => (transverseQuotient_integrable hF ht).aestronglyMeasurable
  · filter_upwards [hpos] with t ht
    filter_upwards [ae_restrict_mem (μ := volume) (isOpen_Ioo.prod isOpen_Ioo).measurableSet]
      with x (hx : x ∈ unitOpenSquare)
    rw [Real.norm_eq_abs, abs_pow]
    exact pow_le_pow_left₀ (abs_nonneg _) (transverseQuotient_bounded hF ht hx) _
  · exact integrable_const _
  · have hd := ae_differentiableAt_on_open (D := unitOpenSquare) (isOpen_Ioo.prod isOpen_Ioo)
      (hF.mono (openBox_subset_closedBox 0 1))
    filter_upwards [hd, ae_restrict_mem (μ := volume) (isOpen_Ioo.prod isOpen_Ioo).measurableSet]
      with x hx (hxD : x ∈ unitOpenSquare)
    have hder : HasDerivAt (fun u => F (x.1, u)) (grad2D F x).2 x.2 :=
      hx.hasFDerivAt.comp_hasDerivAt _ ((hasDerivAt_const x.2 x.1).prodMk (hasDerivAt_id x.2))
    have hh := hder.tendsto_slope_zero.mono_left
      (nhdsWithin_mono _ (show Ioi (0 : ℝ) ⊆ {0}ᶜ from fun _ ht => ne_of_gt ht))
    apply (hh.pow 2).congr'
    have hlt : ∀ᶠ t : ℝ in 𝓝[>] 0, t < 1 - x.2 :=
      nhdsWithin_le_nhds (gt_mem_nhds (sub_pos.mpr hxD.2.2))
    filter_upwards [hlt] with t ht
    rw [transverseQuotient, min_eq_right (by linarith)]
    simp [smul_eq_mul, div_eq_mul_inv, mul_comm, Prod.mk.eta]

/-- The transverse Dirichlet contraction uses only the one-variable
Hardy–Littlewood inequality on pairs of slices. -/
theorem sliceSort1_transverse_dirichlet_le {F : ℝ × ℝ → ℝ} {L K : ℝ≥0}
    (hPS : Classical1DPolyaSzegoDirichlet) (hF : LipschitzOnWith L F unitClosedSquare)
    (hG : LipschitzOnWith K (sliceSort1 F) unitClosedSquare) :
    (∫ x in unitOpenSquare, (grad2D (sliceSort1 F) x).2 ^ 2) ≤
      ∫ x in unitOpenSquare, (grad2D F x).2 ^ 2 := by
  apply le_of_tendsto_of_tendsto (transverseQuotient_tendsto hG) (transverseQuotient_tendsto hF)
  filter_upwards [self_mem_nhdsWithin (a := (0 : ℝ)) (s := Ioi 0)] with t ht
  change 0 < t at ht
  have hiF := transverseQuotient_integrable hF ht
  have hiG := transverseQuotient_integrable hG ht
  unfold IntegrableOn at hiF hiG
  rw [show volume.restrict unitOpenSquare = _ from openBox_restrict_prod 0 1] at hiF hiG ⊢
  rw [integral_prod_symm _ hiF, integral_prod_symm _ hiG]
  apply integral_mono_ae hiG.integral_prod_right hiF.integral_prod_right
  filter_upwards [ae_restrict_mem (μ := volume) (isOpen_Ioo.measurableSet : MeasurableSet (Ioo (0 : ℝ) 1))]
    with z hz
  let z' := min 1 (z + t)
  have hz' : z' ∈ unitInterval := ⟨le_min zero_le_one (by linarith [hz.1]), min_le_left _ _⟩
  have hh := hPS.hL2 (fun s => F (s, z')) (fun s => F (s, z)) L L
    (unit_slice_lipschitz hF hz') (unit_slice_lipschitz hF ⟨hz.1.le, hz.2.le⟩)
  change (∫ s in Ioo (0 : ℝ) 1, (sliceSort1 F (s, z') - sliceSort1 F (s, z)) ^ 2) ≤
    ∫ s in Ioo (0 : ℝ) 1, (F (s, z') - F (s, z)) ^ 2 at hh
  simp only [transverseQuotient, div_pow, integral_div]
  exact div_le_div_of_nonneg_right hh (sq_nonneg _)

private theorem unit_slice_lipschitz_snd {F : ℝ × ℝ → ℝ} {L : ℝ≥0}
    (hF : LipschitzOnWith L F unitClosedSquare) {s : ℝ} (hs : s ∈ unitInterval) :
    LipschitzOnWith L (fun z : ℝ => F (s, z)) unitInterval := by
  apply LipschitzOnWith.of_dist_le_mul
  intro x hx y hy
  simpa [Prod.dist_eq] using hF.dist_le_mul (s, x) ⟨hs, hx⟩ (s, y) ⟨hs, hy⟩

private theorem unit_box_mass {F : ℝ × ℝ → ℝ} {L : ℝ≥0}
    (hF : LipschitzOnWith L F unitClosedSquare) :
    (∫ x in unitOpenSquare, F x) = ∫ s in Ioo (0 : ℝ) 1, ∫ z in Ioo (0 : ℝ) 1, F (s, z) := by
  have hi : Integrable F (volume.restrict unitOpenSquare) :=
    openBox_integrable_data hF (H := fun t => t.2.1) continuous_snd.fst
  rw [show volume.restrict unitOpenSquare = _ from openBox_restrict_prod 0 1] at hi ⊢
  exact integral_prod _ hi

private theorem unit_box_flux_snd {F : ℝ × ℝ → ℝ} {L : ℝ≥0}
    (hF : LipschitzOnWith L F unitClosedSquare) (c : ℝ) :
    (∫ x in unitOpenSquare, (c + x.2) * (grad2D F x).2) =
      (c + 1) * (∫ s in Ioo (0 : ℝ) 1, F (s, 1)) -
      c * (∫ s in Ioo (0 : ℝ) 1, F (s, 0)) - ∫ x in unitOpenSquare, F x := by
  have hi := openBox_integrable_data hF (H := fun t => (c + t.1.2) * t.2.2.2) (by fun_prop)
  rw [unit_box_integral_snd hF (H := fun z q => (c + z) * q) hi, unit_box_mass hF]
  have hface (b : ℝ) (hb : b ∈ unitInterval) :
      Integrable (fun s => F (s, b)) (volume.restrict (Ioo (0 : ℝ) 1)) :=
    ((unit_slice_lipschitz hF hb).continuousOn.integrableOn_compact isCompact_Icc).mono_set
      Ioo_subset_Icc_self
  have h1 := (hface 1 ⟨zero_le_one, le_rfl⟩).const_mul (c + 1)
  have h0 := (hface 0 ⟨le_rfl, zero_le_one⟩).const_mul c
  have hiF : Integrable F (volume.restrict unitOpenSquare) :=
    openBox_integrable_data hF (H := fun t => t.2.1) continuous_snd.fst
  rw [show volume.restrict unitOpenSquare = _ from openBox_restrict_prod 0 1] at hiF
  have iS : Integrable (fun s => ∫ z in Ioo (0 : ℝ) 1, F (s, z))
      (volume.restrict (Ioo (0 : ℝ) 1)) := hiF.integral_prod_left
  have hs := integral_sub (h1.sub h0) iS
  simp only [Pi.sub_apply] at hs
  rw [← integral_const_mul, ← integral_const_mul, ← integral_sub h1 h0, ← hs]
  apply integral_congr_ae
  filter_upwards [ae_restrict_mem (μ := volume) (isOpen_Ioo.measurableSet : MeasurableSet (Ioo (0 : ℝ) 1))]
    with s hs
  exact unit_slice_flux (unit_slice_lipschitz_snd hF ⟨hs.1.le, hs.2.le⟩) c

private theorem sliceSort1_mass_eq {F : ℝ × ℝ → ℝ} {L K : ℝ≥0}
    (hPS : Classical1DPolyaSzegoDirichlet) (hF : LipschitzOnWith L F unitClosedSquare)
    (hG : LipschitzOnWith K (sliceSort1 F) unitClosedSquare) :
    (∫ x in unitOpenSquare, sliceSort1 F x) = ∫ x in unitOpenSquare, F x := by
  have hiF : Integrable F (volume.restrict unitOpenSquare) :=
    openBox_integrable_data hF (H := fun t => t.2.1) continuous_snd.fst
  have hiG : Integrable (sliceSort1 F) (volume.restrict unitOpenSquare) :=
    openBox_integrable_data hG (H := fun t => t.2.1) continuous_snd.fst
  rw [show volume.restrict unitOpenSquare = _ from openBox_restrict_prod 0 1] at hiF hiG ⊢
  rw [integral_prod_symm _ hiG, integral_prod_symm _ hiF]
  apply integral_congr_ae
  filter_upwards [ae_restrict_mem (μ := volume) (isOpen_Ioo.measurableSet : MeasurableSet (Ioo (0 : ℝ) 1))]
    with z hz
  exact hPS.hIntegral (fun s => F (s, z)) id L (unit_slice_lipschitz hF ⟨hz.1.le, hz.2.le⟩)
    continuous_id

/-- Fixed-square integration by parts uses only the slice means on the two
transverse faces and the interior. -/
theorem sliceSort1_transverse_flux_eq {F : ℝ × ℝ → ℝ} {L K : ℝ≥0}
    (hPS : Classical1DPolyaSzegoDirichlet) (hF : LipschitzOnWith L F unitClosedSquare)
    (hG : LipschitzOnWith K (sliceSort1 F) unitClosedSquare) (c : ℝ) :
    (∫ x in unitOpenSquare, (c + x.2) * (grad2D (sliceSort1 F) x).2) =
      ∫ x in unitOpenSquare, (c + x.2) * (grad2D F x).2 := by
  have hm (z : ℝ) (hz : z ∈ unitInterval) :
      (∫ s in Ioo (0 : ℝ) 1, sliceSort1 F (s, z)) = ∫ s in Ioo (0 : ℝ) 1, F (s, z) :=
    hPS.hIntegral (fun s => F (s, z)) id L (unit_slice_lipschitz hF hz) continuous_id
  rw [unit_box_flux_snd hG, unit_box_flux_snd hF, hm 1 ⟨zero_le_one, le_rfl⟩,
    hm 0 ⟨le_rfl, zero_le_one⟩, sliceSort1_mass_eq hPS hF hG]

private theorem rcEnergyOn_unit_decomposition {F : ℝ × ℝ → ℝ} {L : ℝ≥0}
    (hF : LipschitzOnWith L F unitClosedSquare) (c : ℝ) :
    rcEnergyOn unitOpenSquare c F =
      (1 / 2) * ((∫ x in unitOpenSquare, (grad2D F x).1 ^ 2) +
        (∫ x in unitOpenSquare, (grad2D F x).2 ^ 2) +
        (∫ x in unitOpenSquare, (c + x.1) ^ 2 + (c + x.2) ^ 2)) -
      (∫ x in unitOpenSquare, (c + x.1) * (grad2D F x).1) -
      (∫ x in unitOpenSquare, (c + x.2) * (grad2D F x).2) +
      ∫ x in unitOpenSquare, F x := by
  have h1 := openBox_integrable_data hF (H := fun t => t.2.2.1 ^ 2) (by fun_prop)
  have h2 := openBox_integrable_data hF (H := fun t => t.2.2.2 ^ 2) (by fun_prop)
  have h3 := openBox_integrable_data hF (H := fun t => (c + t.1.1) ^ 2 + (c + t.1.2) ^ 2) (by fun_prop)
  have h4 := openBox_integrable_data hF (H := fun t => (c + t.1.1) * t.2.2.1) (by fun_prop)
  have h5 := openBox_integrable_data hF (H := fun t => (c + t.1.2) * t.2.2.2) (by fun_prop)
  have h6 := openBox_integrable_data hF (H := fun t => t.2.1) (by fun_prop)
  change Integrable (fun x => (grad2D F x).1 ^ 2) (volume.restrict unitOpenSquare) at h1
  change Integrable (fun x => (grad2D F x).2 ^ 2) (volume.restrict unitOpenSquare) at h2
  change Integrable (fun x : ℝ × ℝ => (c + x.1) ^ 2 + (c + x.2) ^ 2)
    (volume.restrict unitOpenSquare) at h3
  change Integrable (fun x => (c + x.1) * (grad2D F x).1) (volume.restrict unitOpenSquare) at h4
  change Integrable (fun x => (c + x.2) * (grad2D F x).2) (volume.restrict unitOpenSquare) at h5
  change Integrable F (volume.restrict unitOpenSquare) at h6
  let j₁ : ℝ × ℝ → ℝ := fun x => (grad2D F x).1 ^ 2
  let j₂ : ℝ × ℝ → ℝ := fun x => (grad2D F x).2 ^ 2
  let j₃ : ℝ × ℝ → ℝ := fun x => (c + x.1) ^ 2 + (c + x.2) ^ 2
  let j₄ : ℝ × ℝ → ℝ := fun x => (c + x.1) * (grad2D F x).1
  let j₅ : ℝ × ℝ → ℝ := fun x => (c + x.2) * (grad2D F x).2
  let j : ℝ × ℝ → ℝ := fun x => (1 / 2) * ((j₁ + j₂ + j₃) x)
  have hj : Integrable j (volume.restrict unitOpenSquare) :=
    ((h1.add h2).add h3).const_mul (1 / 2)
  have hJ : rcIntegrand c F = j - j₄ - j₅ + F := by
    funext x
    simp only [rcIntegrand, sqDist2D, j, j₁, j₂, j₃, j₄, j₅, Pi.add_apply, Pi.sub_apply]
    ring
  unfold rcEnergyOn
  rw [hJ]
  have J₆ : (∫ x in unitOpenSquare, (j - j₄ - j₅ + F) x) =
      (∫ x in unitOpenSquare, (j - j₄ - j₅) x) + ∫ x in unitOpenSquare, F x :=
    integral_add ((hj.sub h4).sub h5) h6
  have J₅ : (∫ x in unitOpenSquare, (j - j₄ - j₅) x) =
      (∫ x in unitOpenSquare, (j - j₄) x) - ∫ x in unitOpenSquare, j₅ x :=
    integral_sub (hj.sub h4) h5
  have J₄ : (∫ x in unitOpenSquare, (j - j₄) x) =
      (∫ x in unitOpenSquare, j x) - ∫ x in unitOpenSquare, j₄ x := integral_sub hj h4
  have J₃ : (∫ x in unitOpenSquare, (j₁ + j₂ + j₃) x) =
      (∫ x in unitOpenSquare, (j₁ + j₂) x) + ∫ x in unitOpenSquare, j₃ x :=
    integral_add (h1.add h2) h3
  have J₂ : (∫ x in unitOpenSquare, (j₁ + j₂) x) =
      (∫ x in unitOpenSquare, j₁ x) + ∫ x in unitOpenSquare, j₂ x := integral_add h1 h2
  rw [J₆, J₅, J₄, show (∫ x in unitOpenSquare, j x) =
    (1 / 2) * ∫ x in unitOpenSquare, (j₁ + j₂ + j₃) x from integral_const_mul _ _, J₃, J₂]

/-- Axial and transverse contractions and the two flux comparisons assemble
into the original square energy inequality. -/
theorem sliceSort1_energy_le_of_classical1D {F : ℝ × ℝ → ℝ} {c : ℝ}
    (hPS : Classical1DPolyaSzegoDirichlet) (hc : ConvexOn ℝ unitClosedSquare F)
    (ht : ContinuousOn F unitClosedSquare) (hLip : IsLipschitzOnSquare F) (hc₀ : 0 ≤ c) :
    rcEnergyOn unitOpenSquare c (sliceSort1 F) ≤ rcEnergyOn unitOpenSquare c F := by
  obtain ⟨L, hL, hFL⟩ := hLip
  obtain ⟨K, hK, hGL⟩ := sliceSort1_lipschitzOnSquare hc ht ⟨L, hL, hFL⟩
  have hF := lipschitzOnWith_of_coordinate_lipschitz hL hFL
  have hG := lipschitzOnWith_of_coordinate_lipschitz hK hGL
  have h1 := integral_mono_fubini_fst hG hF (H := fun _ q => q ^ 2) (by fun_prop) (by
    intro z hz
    exact hPS.hDirichlet (fun s => F (s, z)) _ (unit_slice_lipschitz hF ⟨hz.1.le, hz.2.le⟩))
  have h2 := sliceSort1_transverse_dirichlet_le hPS hF hG
  have h3 := integral_mono_fubini_fst hF hG (H := fun s q => (c + s) * q) (by fun_prop) (by
    intro z hz
    exact sliceSort1_axial_flux_le hPS hc ht hF ⟨L, hL, hFL⟩ ⟨hz.1.le, hz.2.le⟩ hc₀)
  rw [rcEnergyOn_unit_decomposition hG, rcEnergyOn_unit_decomposition hF,
    sliceSort1_mass_eq hPS hF hG, sliceSort1_transverse_flux_eq hPS hF hG]
  linarith

private theorem rcEnergyOn_unit_swap {F : ℝ × ℝ → ℝ} {L : ℝ≥0}
    (hF : LipschitzOnWith L F unitClosedSquare) (c : ℝ) :
    rcEnergyOn unitOpenSquare c (F ∘ Prod.swap) = rcEnergyOn unitOpenSquare c F := by
  unfold rcEnergyOn
  rw [show volume.restrict unitOpenSquare = _ from openBox_restrict_prod 0 1]
  rw [← integral_prod_swap (rcIntegrand c F)]
  have hd := ae_differentiableAt_on_open (D := unitOpenSquare) (isOpen_Ioo.prod isOpen_Ioo)
    (hF.mono (openBox_subset_closedBox 0 1))
  rw [show volume.restrict unitOpenSquare = _ from openBox_restrict_prod 0 1] at hd
  apply integral_congr_ae
  filter_upwards [(Measure.measurePreserving_swap
    (μ := volume.restrict (Ioo (0 : ℝ) 1)) (ν := volume.restrict (Ioo (0 : ℝ) 1))).quasiMeasurePreserving.ae hd]
    with x hx
  let S := (ContinuousLinearEquiv.prodComm ℝ ℝ ℝ).toContinuousLinearMap
  have hS : HasFDerivAt (@Prod.swap ℝ ℝ) S x := S.hasFDerivAt
  have h := (hx.hasFDerivAt.comp x hS).fderiv
  unfold rcIntegrand sqDist2D grad2D
  change _ = rcIntegrand c F x.swap
  unfold rcIntegrand sqDist2D grad2D
  rw [h]
  change (1 / 2) * ((fderiv ℝ F x.swap (0, 1) - (c + x.1)) ^ 2 +
    (fderiv ℝ F x.swap (1, 0) - (c + x.2)) ^ 2) + F x.swap = _
  rw [add_comm ((fderiv ℝ F x.swap (0, 1) - (c + x.1)) ^ 2)]
  rfl

private theorem exists_square_lipschitzOnWith {F : ℝ × ℝ → ℝ}
    (hF : IsLipschitzOnSquare F) : ∃ L : ℝ≥0, LipschitzOnWith L F unitClosedSquare := by
  obtain ⟨L, hL, hh⟩ := hF
  exact ⟨_, lipschitzOnWith_of_coordinate_lipschitz hL hh⟩

theorem sliceSort2_energy_le_of_classical1D {F : ℝ × ℝ → ℝ} {c : ℝ}
    (hPS : Classical1DPolyaSzegoDirichlet) (hc : ConvexOn ℝ unitClosedSquare F)
    (ht : ContinuousOn F unitClosedSquare) (hLip : IsLipschitzOnSquare F) (hc₀ : 0 ≤ c) :
    rcEnergyOn unitOpenSquare c (sliceSort2 F) ≤ rcEnergyOn unitOpenSquare c F := by
  obtain ⟨_, hL⟩ := exists_square_lipschitzOnWith hLip
  have hs := sliceSort1_energy_le_of_classical1D hPS (swap_convexOn hc) (swap_continuousOn ht)
    (swap_lipschitzOnSquare hLip) hc₀
  obtain ⟨_, hSL⟩ := exists_square_lipschitzOnWith
    (sliceSort1_lipschitzOnSquare (swap_convexOn hc) (swap_continuousOn ht)
      (swap_lipschitzOnSquare hLip))
  change rcEnergyOn unitOpenSquare c (sliceSort1 (F ∘ Prod.swap) ∘ Prod.swap) ≤ _
  rw [rcEnergyOn_unit_swap hSL, ← rcEnergyOn_unit_swap hL]
  exact hs

private theorem unitFlip_mapsTo_square : MapsTo unitFlipHomeo unitClosedSquare unitClosedSquare :=
  fun x hx => by rwa [← unitFlip_preimage_unitClosedSquare] at hx

private theorem unitFlip_preserves_combination (x y : ℝ × ℝ) {b c : ℝ} (hbc : b + c = 1) :
    unitFlipHomeo (b • x + c • y) = b • unitFlipHomeo x + c • unitFlipHomeo y := by
  ext
  · change 1 - (b * x.1 + c * y.1) = b * (1 - x.1) + c * (1 - y.1)
    linear_combination -hbc
  · change 1 - (b * x.2 + c * y.2) = b * (1 - x.2) + c * (1 - y.2)
    linear_combination -hbc

private theorem inward_convexOn {F : ℝ × ℝ → ℝ} (hc : ConvexOn ℝ unitClosedSquare F) (a : ℝ) :
    ConvexOn ℝ unitClosedSquare (inwardTransform a F) := by
  refine ⟨hc.1, fun x hx y hy b c hb hc' hbc => ?_⟩
  have hh := hc.2 (unitFlip_mapsTo_square hx) (unitFlip_mapsTo_square hy) hb hc' hbc
  rw [← unitFlip_preserves_combination x y hbc] at hh
  change F (unitFlipHomeo (b • x + c • y)) + (a + 1) * ((b • x + c • y).1 + (b • x + c • y).2) ≤
    b * (F (unitFlipHomeo x) + (a + 1) * (x.1 + x.2)) +
    c * (F (unitFlipHomeo y) + (a + 1) * (y.1 + y.2))
  change F (unitFlipHomeo (b • x + c • y)) ≤ b * F (unitFlipHomeo x) + c * F (unitFlipHomeo y) at hh
  change F (unitFlipHomeo (b • x + c • y)) +
    (a + 1) * ((b * x.1 + c * y.1) + (b * x.2 + c * y.2)) ≤ _
  nlinarith only [hh]

private theorem inward_continuousOn {F : ℝ × ℝ → ℝ} (ht : ContinuousOn F unitClosedSquare) (a : ℝ) :
    ContinuousOn (inwardTransform a F) unitClosedSquare :=
  (ht.comp unitFlipHomeo.continuous.continuousOn unitFlip_mapsTo_square).add
    (continuous_const.mul (continuous_fst.add continuous_snd)).continuousOn

private theorem flip_add_coord_lipschitz {F : ℝ × ℝ → ℝ}
    (hF : IsLipschitzOnSquare F) (a : ℝ) :
    IsLipschitzOnSquare (fun x => F (unitFlipHomeo x) + a * (x.1 + x.2)) := by
  obtain ⟨L, hL, hFL⟩ := hF
  refine ⟨L + |a|, by positivity, fun x hx y hy => ?_⟩
  have h := hFL _ (unitFlip_mapsTo_square hx) _ (unitFlip_mapsTo_square hy)
  simp only [unitFlipHomeo_apply] at h
  rw [show (1 - x.1) - (1 - y.1) = -(x.1 - y.1) by ring,
    show (1 - x.2) - (1 - y.2) = -(x.2 - y.2) by ring, abs_neg, abs_neg] at h
  change |F (unitFlipHomeo x) + a * (x.1 + x.2) -
    (F (unitFlipHomeo y) + a * (y.1 + y.2))| ≤ _
  rw [show F (unitFlipHomeo x) + a * (x.1 + x.2) -
    (F (unitFlipHomeo y) + a * (y.1 + y.2)) =
      (F (unitFlipHomeo x) - F (unitFlipHomeo y)) + a * ((x.1 - y.1) + (x.2 - y.2)) by ring]
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul, add_mul]
  exact add_le_add h (mul_le_mul_of_nonneg_left (abs_add_le _ _) (abs_nonneg _))

private theorem outward_lipschitz {F : ℝ × ℝ → ℝ} (hF : IsLipschitzOnSquare F) (a : ℝ) :
    IsLipschitzOnSquare (outwardUntransform a F) := by
  obtain ⟨L, hL, h⟩ := flip_add_coord_lipschitz hF (a + 1)
  exact ⟨L, hL, fun x hx y hy => by
    dsimp [outwardUntransform]
    convert h x hx y hy using 2
    simp only [unitFlipHomeo_apply]
    ring⟩

/-- The original and inward-transformed competitors satisfy all eighteen
fields of the square rearrangement interface. -/
theorem polyaSzegoSliceRearrangement_of_classical1D {a : ℝ} (Mmin : Ch44MinimizerAt a)
    (hPS : Classical1DPolyaSzegoDirichlet) : PolyaSzegoSliceRearrangement a Mmin.v := by
  have hC := inward_convexOn Mmin.hConv a
  have hT := inward_continuousOn Mmin.hCont a
  have hL : IsLipschitzOnSquare (inwardTransform a Mmin.v) :=
    flip_add_coord_lipschitz Mmin.hLip (a + 1)
  exact {
    hSortedConv1 := sliceSort1_convexOn Mmin.hConv Mmin.hCont
    hSortedCont1 := sliceSort1_continuousOn Mmin.hConv Mmin.hCont Mmin.hLip
    hSortedLip1 := sliceSort1_lipschitzOnSquare Mmin.hConv Mmin.hCont Mmin.hLip
    hSortedNonneg1 := fun _ => sliceSort1_nonneg Mmin.hCont Mmin.hNonneg
    hSortedEnergy1 := sliceSort1_energy_le_of_classical1D hPS Mmin.hConv Mmin.hCont Mmin.hLip Mmin.ha
    hSortedConv2 := sliceSort2_convexOn Mmin.hConv Mmin.hCont
    hSortedCont2 := sliceSort2_continuousOn Mmin.hConv Mmin.hCont Mmin.hLip
    hSortedLip2 := sliceSort2_lipschitzOnSquare Mmin.hConv Mmin.hCont Mmin.hLip
    hSortedNonneg2 := fun _ => sliceSort2_nonneg Mmin.hCont Mmin.hNonneg
    hSortedEnergy2 := sliceSort2_energy_le_of_classical1D hPS Mmin.hConv Mmin.hCont Mmin.hLip Mmin.ha
    hInwardSortedConv1 := sliceSort1_convexOn hC hT
    hInwardSortedCont1 := sliceSort1_continuousOn hC hT hL
    hInwardSortedLip1 := sliceSort1_lipschitzOnSquare hC hT hL
    hInwardSortedEnergy1 := sliceSort1_energy_le_of_classical1D hPS hC hT hL le_rfl
    hInwardSortedConv2 := sliceSort2_convexOn hC hT
    hInwardSortedCont2 := sliceSort2_continuousOn hC hT hL
    hInwardSortedLip2 := sliceSort2_lipschitzOnSquare hC hT hL
    hInwardSortedEnergy2 := sliceSort2_energy_le_of_classical1D hPS hC hT hL le_rfl }

/-- The economic slope bound needs only minimization and the classical
one-variable rearrangement inputs, including at zero translation. -/
theorem ch44_hUpperSlope_of_classical1D {a : ℝ} (Mmin : Ch44MinimizerAt a)
    (hPS : Classical1DPolyaSzegoDirichlet) :
    (∀ x y : ℝ × ℝ, x ∈ unitClosedSquare → y ∈ unitClosedSquare → x.1 ≤ y.1 → x.2 ≤ y.2 →
      inwardTransform a Mmin.v x ≤ inwardTransform a Mmin.v y) ∧
    (∀ x y : ℝ × ℝ, x ∈ unitClosedSquare → y ∈ unitClosedSquare → x.1 ≤ y.1 → x.2 ≤ y.2 →
      0 ≤ Mmin.v y - Mmin.v x ∧ Mmin.v y - Mmin.v x ≤
        (a + 1) * ((y.1 - x.1) + (y.2 - x.2))) := by
  have hpack := polyaSzegoSliceRearrangement_of_classical1D Mmin hPS
  obtain ⟨_, hV⟩ := exists_square_lipschitzOnWith Mmin.hLip
  obtain ⟨_, h1⟩ := exists_square_lipschitzOnWith (outward_lipschitz hpack.hInwardSortedLip1 a)
  obtain ⟨_, h2⟩ := exists_square_lipschitzOnWith (outward_lipschitz hpack.hInwardSortedLip2 a)
  have hd {F : ℝ × ℝ → ℝ} {L : ℝ≥0} (hF : LipschitzOnWith L F unitClosedSquare) :
      ∀ᵐ x ∂(volume.restrict unitOpenSquare), DifferentiableAt ℝ F x :=
    ae_differentiableAt_on_open (isOpen_Ioo.prod isOpen_Ioo) (hF.mono (openBox_subset_closedBox 0 1))
  exact ch44_hUpperSlope_of_rearrangement Mmin hpack (hd hV) (rc_integrable_of_lipschitz hV a)
    (hd h1) (rc_integrable_of_lipschitz h1 a) (hd h2) (rc_integrable_of_lipschitz h2 a)

/-- The derivative of a scalar function paired with the affine field `q - x`. -/
noncomputable def affineFlux (q : ℝ × ℝ) (w : ℝ × ℝ → ℝ) (x : ℝ × ℝ) : ℝ :=
  (q.1 - x.1) * (grad2D w x).1 + (q.2 - x.2) * (grad2D w x).2

private theorem lift_lipschitz {W A : ℝ × ℝ → ℝ} {L K : ℝ≥0}
    (hW : LipschitzOnWith L W closedReflectedSquare) (hA : LipschitzOnWith K A closedReflectedSquare) :
    LipschitzOnWith (K + L) (fun y => max (A y - W y) 0) closedReflectedSquare := by
  apply LipschitzOnWith.of_dist_le_mul
  intro x hx y hy
  have hd := lipschitzWith_max.dist_le_mul (A x - W x, (0 : ℝ)) (A y - W y, 0)
  exact (by simpa [Prod.dist_eq] using hd :
    dist (max (A x - W x) 0) (max (A y - W y) 0) ≤ dist (A x - W x) (A y - W y)).trans
    ((hA.sub hW).dist_le_mul x hx y hy)

private theorem grad2D_lift_active_or_zero {W A w : ℝ × ℝ → ℝ} {x q : ℝ × ℝ}
    (hw : w = fun y => max (A y - W y) 0)
    (hW : DifferentiableAt ℝ W x) (hwD : DifferentiableAt ℝ w x)
    (hA : HasFDerivAt A (q.1 • ContinuousLinearMap.fst ℝ ℝ ℝ +
      q.2 • ContinuousLinearMap.snd ℝ ℝ ℝ) x) :
    (grad2D w x).1 = 0 ∧ (grad2D w x).2 = 0 ∨
      (grad2D W x).1 + (grad2D w x).1 = q.1 ∧ (grad2D W x).2 + (grad2D w x).2 = q.2 := by
  by_cases hpos : 0 < w x
  · have hn : 0 < A x - W x := by simpa [hw] using hpos
    have hne : w =ᶠ[𝓝 x] fun y => A y - W y := by
      have hc : ContinuousAt (fun y => A y - W y) x := hA.continuousAt.sub hW.continuousAt
      have hpos' : ∀ᶠ y in 𝓝 x, 0 < A y - W y := hc (lt_mem_nhds hn)
      filter_upwards [hpos'] with y hy
      simp [hw, max_eq_left hy.le]
    have hfd := (hA.sub hW.hasFDerivAt).fderiv
    change fderiv ℝ (fun y => A y - W y) x = _ at hfd
    right
    unfold grad2D
    rw [hne.fderiv_eq, hfd]
    simp [smul_eq_mul]
  · have hx : w x = 0 := le_antisymm (not_lt.mp hpos) (by simp [hw])
    have hmin : IsLocalMin w x := by
      filter_upwards with y
      rw [hx, hw]
      exact le_max_right _ _
    left
    simp [grad2D, hmin.hasFDerivAt_eq_zero hwD.hasFDerivAt]

/-- The first variation of every admissible affine lift bounds its Dirichlet
energy by the integral of its affine flux plus its mass. -/
theorem dirichletEnergyD_le_first_variation_of_lift
    {W A : ℝ × ℝ → ℝ} {L K : ℝ≥0} {q : ℝ × ℝ}
    (hW : LipschitzOnWith L W closedReflectedSquare)
    (hA : ∀ x : ℝ × ℝ, HasFDerivAt A (q.1 • ContinuousLinearMap.fst ℝ ℝ ℝ +
      q.2 • ContinuousLinearMap.snd ℝ ℝ ℝ) x)
    (hALip : LipschitzOnWith K A closedReflectedSquare)
    (hmin : ∀ t : ℝ, 0 < t → t ≤ 1 →
      reflectedEnergyD W ≤ reflectedEnergyD (fun y => W y + t * max (A y - W y) 0)) :
    let w := fun y => max (A y - W y) 0
    dirichletEnergyD w ≤ ∫ x in reflectedSquare, affineFlux q w x + w x := by
  intro w
  let E := dirichletEnergyD w
  let B := ∫ x in reflectedSquare, affineFlux q w x + w x
  change E ≤ B
  have hw : LipschitzOnWith (K + L) w closedReflectedSquare := lift_lipschitz hW hALip
  have hwd := ae_differentiableAt_on_open (D := reflectedSquare) (isOpen_Ioo.prod isOpen_Ioo)
    (hw.mono (openBox_subset_closedBox (-1) 1))
  have hWd := ae_differentiableAt_on_open (D := reflectedSquare) (isOpen_Ioo.prod isOpen_Ioo)
    (hW.mono (openBox_subset_closedBox (-1) 1))
  have iW := rc_integrable_of_lipschitz hW 0
  have iB : IntegrableOn (fun x => affineFlux q w x + w x) reflectedSquare volume :=
    openBox_integrable_data hw (H := fun t => (q.1 - t.1.1) * t.2.2.1 +
      (q.2 - t.1.2) * t.2.2.2 + t.2.1) (by fun_prop)
  have iE : IntegrableOn (fun x => sqNorm2D (grad2D w x)) reflectedSquare volume :=
    openBox_integrable_data hw (H := fun t => t.2.2.1 ^ 2 + t.2.2.2 ^ 2) (by fun_prop)
  have hinc (t : ℝ) : reflectedEnergyD (fun x => W x + t * w x) =
      reflectedEnergyD W + (t * B + ((1 / 2) * t ^ 2 - t) * E) := by
    unfold reflectedEnergyD rcEnergyOn B E dirichletEnergyD
    change Integrable (rcIntegrand 0 W) (volume.restrict reflectedSquare) at iW
    unfold IntegrableOn at iB iE
    have heq := integral_add iW ((iB.const_mul t).add (iE.const_mul ((1 / 2) * t ^ 2 - t)))
    simp only [Pi.add_apply] at heq
    simp only [← integral_const_mul,
      ← integral_add (iB.const_mul t) (iE.const_mul ((1 / 2) * t ^ 2 - t))]
    rw [← heq]
    apply integral_congr_ae
    filter_upwards [hWd, hwd] with x hx hwx
    have hgrad := (hx.hasFDerivAt.add (hwx.hasFDerivAt.const_mul t)).fderiv
    change fderiv ℝ (fun y => W y + t * w y) x = _ at hgrad
    have hcases := grad2D_lift_active_or_zero (show w = _ from rfl) hx hwx (hA x)
    have hpair : grad2D (fun y => W y + t * w y) x =
        ( (grad2D W x).1 + t * (grad2D w x).1, (grad2D W x).2 + t * (grad2D w x).2) := by
      unfold grad2D
      rw [hgrad]
      ext <;> simp [smul_eq_mul]
    change rcIntegrand 0 (fun y => W y + t * w y) x =
      rcIntegrand 0 W x + (t * (affineFlux q w x + w x) +
        ((1 / 2) * t ^ 2 - t) * sqNorm2D (grad2D w x))
    unfold rcIntegrand sqDist2D affineFlux sqNorm2D
    rw [hpair]
    dsimp only
    simp only [zero_add]
    rcases hcases with ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩
    · simp [h₁, h₂]
      ring
    · rw [← h₁, ← h₂]
      ring
  have hsmall : ∀ᶠ t : ℝ in 𝓝[>] 0, E ≤ B + t * E / 2 := by
    filter_upwards [self_mem_nhdsWithin (a := (0 : ℝ)) (s := Ioi 0),
      nhdsWithin_le_nhds (gt_mem_nhds (show (0 : ℝ) < 1 by norm_num))] with t ht ht₁
    have hh := hmin t ht ht₁.le
    change reflectedEnergyD W ≤ reflectedEnergyD (fun y => W y + t * w y) at hh
    rw [hinc] at hh
    apply le_of_mul_le_mul_left _ ht
    nlinarith only [hh]
  have hlim : Tendsto (fun t : ℝ => B + t * E / 2) (𝓝[>] 0) (𝓝 B) := by
    have hc : Continuous (fun t : ℝ => B + t * E / 2) := by fun_prop
    simpa using (hc.continuousAt (x := (0 : ℝ))).tendsto.mono_left
      (nhdsWithin_le_nhds (s := Ioi 0))
  exact le_of_tendsto_of_tendsto tendsto_const_nhds hlim hsmall

/-- A Fubini estimate for horizontal segments in any rotated coordinate system.
The projection bound comes from the width of the inner set. The line energy
comes from the endpoint values and the one-dimensional FTC. -/
theorem rotated_slice_energy_bound
    {D T : Set (ℝ × ℝ)} {w G : ℝ × ℝ → ℝ} {h r E A : ℝ}
    (hh : 0 < h) (hr : 0 < r) (hD : MeasurableSet D)
    (hT : T ⊆ Icc (-r / 2) (r / 2) ×ˢ (Prod.snd '' T))
    (hProjFin : volume (Prod.snd '' T) ≠ ⊤)
    (hVol : A / 4 ≤ (volume T).toReal)
    (hInt : IntegrableOn (fun x => G x ^ 2) D volume)
    (hE : (∫ x in D, G x ^ 2) ≤ E)
    (hLines : ∀ᵐ z ∂(volume.restrict (Prod.snd '' T)), ∃ s : ℝ,
      -r ≤ s ∧ s ≤ r ∧ h / 4 ≤ w (s, z) ∧ w (r, z) = 0 ∧
      (∀ u ∈ Ioo s r, (u, z) ∈ D) ∧
      (w (r, z) - w (s, z) = ∫ u in s..r, G (u, z)) ∧
      IntervalIntegrable (fun u => G (u, z)) volume s r ∧
      IntervalIntegrable (fun u => G (u, z) ^ 2) volume s r) :
    A * h ^ 2 ≤ 128 * r ^ 2 * E := by
  let J := Prod.snd '' T
  let c := h ^ 2 / (32 * r)
  let f := D.indicator (fun x => G x ^ 2)
  have hf : Integrable f volume := (integrable_indicator_iff hD).mpr hInt
  have hwidth : (volume T).toReal ≤ r * (volume J).toReal := by
    have hm : volume T ≤ volume (Icc (-r / 2) (r / 2) ×ˢ J) := measure_mono hT
    have he : volume (Icc (-r / 2) (r / 2) ×ˢ J) = ENNReal.ofReal r * volume J := by
      change ((volume : Measure ℝ).prod volume) _ = _
      rw [Measure.prod_prod, Real.volume_Icc,
        show r / 2 - -r / 2 = r by ring]
    rw [he] at hm
    have hfin : ENNReal.ofReal r * volume J ≠ ⊤ := ENNReal.mul_ne_top ENNReal.ofReal_ne_top hProjFin
    simpa [ENNReal.toReal_mul, ENNReal.toReal_ofReal hr.le] using ENNReal.toReal_mono hfin hm
  have hFubini : (∫ x in D, G x ^ 2) = ∫ z : ℝ, ∫ s : ℝ, f (s, z) := by
    rw [← integral_indicator hD]
    exact integral_prod_symm _ hf
  have hfSlices : Integrable (fun z : ℝ => ∫ s : ℝ, f (s, z)) volume := hf.integral_prod_right
  have hlineLeb : ∀ᵐ z ∂(volume.restrict J), c ≤ ∫ s : ℝ, f (s, z) := by
    have hsInt := ae_mono (Measure.restrict_le_self (s := J)) hf.prod_left_ae
    filter_upwards [hLines, hsInt] with z hz hiz
    obtain ⟨s, hs₁, hs₂, hs₃, hs₄, hseg, hFTC, hI₁, hI₂⟩ := hz
    have hcs := horizontal_slice_energy_lower_bound (g := fun u => w (u, z))
      hh hr hs₁ hs₂ hFTC hI₁ hI₂ hs₃ hs₄
    rw [intervalIntegral.integral_of_le hs₂, integral_Ioc_eq_integral_Ioo] at hcs
    have heq : (∫ u in Ioo s r, G (u, z) ^ 2) = ∫ u in Ioo s r, f (u, z) :=
      setIntegral_congr_fun isOpen_Ioo.measurableSet
        (fun u hu => by simp [f, hseg u hu])
    rw [heq] at hcs
    exact hcs.trans (setIntegral_le_integral hiz (Eventually.of_forall fun u =>
      indicator_nonneg (fun _ _ => sq_nonneg _) _))
  have hcInt : IntegrableOn (fun _ : ℝ => c) J volume :=
    integrableOn_const hProjFin
  have hbound : c * (volume J).toReal ≤ E := by
    have he := integral_mono_ae hcInt hfSlices.integrableOn hlineLeb
    rw [setIntegral_const, smul_eq_mul, mul_comm] at he
    apply he.trans
    apply le_trans (setIntegral_le_integral hfSlices (Eventually.of_forall fun z =>
      integral_nonneg fun u => indicator_nonneg (fun _ _ => sq_nonneg _) _))
    rw [← hFubini]
    exact hE
  have h₁ : A / 4 ≤ r * (volume J).toReal := hVol.trans hwidth
  have h₂ := mul_le_mul_of_nonneg_right h₁ (sq_nonneg h)
  have h₄ : h ^ 2 * (volume J).toReal ≤ E * (32 * r) := by
    exact (div_le_iff₀ (show 0 < 32 * r by positivity)).mp (by simpa [c, div_mul_eq_mul_div] using hbound)
  nlinarith only [h₂, mul_le_mul_of_nonneg_left h₄ hr.le]

private theorem absReflect_mapsTo_closed : MapsTo absReflect closedReflectedSquare unitClosedSquare :=
  fun _ hx => ⟨⟨abs_nonneg _, abs_le.mpr hx.1⟩, ⟨abs_nonneg _, abs_le.mpr hx.2⟩⟩

private theorem evenReflect_convexOn_closed {U : ℝ × ℝ → ℝ}
    (hc : ConvexOn ℝ unitClosedSquare U)
    (hm : ∀ x y : ℝ × ℝ, x ∈ unitClosedSquare → y ∈ unitClosedSquare → x.1 ≤ y.1 → x.2 ≤ y.2 →
      U x ≤ U y) : ConvexOn ℝ closedReflectedSquare (evenReflect U) := by
  have hD : Convex ℝ closedReflectedSquare := (convex_Icc (-1 : ℝ) 1).prod (convex_Icc _ _)
  refine ⟨hD, fun x hx y hy b c hb hc' hbc => ?_⟩
  have hB := hc.1 (absReflect_mapsTo_closed hx) (absReflect_mapsTo_closed hy) hb hc' hbc
  have hA := absReflect_mapsTo_closed (hD hx hy hb hc' hbc)
  have h₁ (s t : ℝ) : |b * s + c * t| ≤ b * |s| + c * |t| := by
    simpa [abs_mul, abs_of_nonneg hb, abs_of_nonneg hc'] using abs_add_le (b * s) (c * t)
  exact (hm _ _ hA hB (h₁ x.1 y.1) (h₁ x.2 y.2)).trans
    (hc.2 (absReflect_mapsTo_closed hx) (absReflect_mapsTo_closed hy) hb hc' hbc)

private theorem inward_obstacle {a : ℝ} (Mmin : Ch44MinimizerAt a) (y : ℝ × ℝ)
    (hy : y ∈ unitClosedSquare) : (a + 1) * (y.1 + y.2) ≤ inwardTransform a Mmin.v y :=
  le_add_of_nonneg_left (Mmin.hNonneg _ (unitFlip_mapsTo_square hy))

private theorem inward_secant_lipschitz {a : ℝ} (Mmin : Ch44MinimizerAt a)
    (hPS : Classical1DPolyaSzegoDirichlet) :
    ∀ x ∈ unitClosedSquare, ∀ y ∈ unitClosedSquare,
      |inwardTransform a Mmin.v x - inwardTransform a Mmin.v y| ≤
        (a + 1) * (|x.1 - y.1| + |x.2 - y.2|) := by
  let U := inwardTransform a Mmin.v
  have hSlope := ch44_hUpperSlope_of_classical1D Mmin hPS
  have hcomp (x y : ℝ × ℝ) (hx : x ∈ unitClosedSquare) (hy : y ∈ unitClosedSquare)
      (h1 : x.1 ≤ y.1) (h2 : x.2 ≤ y.2) :
      U y - U x ≤ (a + 1) * ((y.1 - x.1) + (y.2 - x.2)) := by
    have h := (hSlope.2 (unitFlipHomeo y) (unitFlipHomeo x) (unitFlip_mapsTo_square hy)
      (unitFlip_mapsTo_square hx) (sub_le_sub_left h1 1) (sub_le_sub_left h2 1)).1
    dsimp [U, inwardTransform] at *
    change 0 ≤ Mmin.v (1 - x.1, 1 - x.2) - Mmin.v (1 - y.1, 1 - y.2) at h
    nlinarith only [h]
  intro x hx y hy
  let u := (min x.1 y.1, min x.2 y.2)
  let v := (max x.1 y.1, max x.2 y.2)
  have hu : u ∈ unitClosedSquare :=
    ⟨⟨le_min hx.1.1 hy.1.1, (min_le_left _ _).trans hx.1.2⟩,
     ⟨le_min hx.2.1 hy.2.1, (min_le_left _ _).trans hx.2.2⟩⟩
  have hv : v ∈ unitClosedSquare :=
    ⟨⟨hx.1.1.trans (le_max_left _ _), max_le hx.1.2 hy.1.2⟩,
     ⟨hx.2.1.trans (le_max_left _ _), max_le hx.2.2 hy.2.2⟩⟩
  have h₁ := hSlope.1 u x hu hx (min_le_left _ _) (min_le_left _ _)
  have h₂ := hSlope.1 u y hu hy (min_le_right _ _) (min_le_right _ _)
  have h₃ := hSlope.1 x v hx hv (le_max_left _ _) (le_max_left _ _)
  have h₄ := hSlope.1 y v hy hv (le_max_right _ _) (le_max_right _ _)
  have h := hcomp u v hu hv (min_le_max) (min_le_max)
  change U v - U u ≤ (a + 1) * ((max x.1 y.1 - min x.1 y.1) + (max x.2 y.2 - min x.2 y.2)) at h
  rw [max_sub_min_eq_abs, max_sub_min_eq_abs, abs_sub_comm y.1 x.1, abs_sub_comm y.2 x.2] at h
  exact abs_le.mpr ⟨by linarith, by linarith⟩

private theorem reflected_model_data {a : ℝ} (Mmin : Ch44MinimizerAt a)
    (hPS : Classical1DPolyaSzegoDirichlet) :
    let W := evenReflect (inwardTransform a Mmin.v)
    ConvexOn ℝ closedReflectedSquare W ∧
    (∀ x ∈ closedReflectedSquare, (a + 1) * (|x.1| + |x.2|) ≤ W x) ∧
    ∀ x ∈ closedReflectedSquare, ∀ y ∈ closedReflectedSquare,
      |W x - W y| ≤ (a + 1) * (|x.1 - y.1| + |x.2 - y.2|) := by
  intro W
  refine ⟨evenReflect_convexOn_closed (inward_convexOn Mmin.hConv a)
    (ch44_hUpperSlope_of_classical1D Mmin hPS).1,
    fun x hx => inward_obstacle Mmin (absReflect x) (absReflect_mapsTo_closed hx), ?_⟩
  intro x hx y hy
  exact (inward_secant_lipschitz Mmin hPS (absReflect x) (absReflect_mapsTo_closed hx)
    (absReflect y) (absReflect_mapsTo_closed hy)).trans
      (mul_le_mul_of_nonneg_left (add_le_add (abs_abs_sub_abs_le x.1 y.1)
        (abs_abs_sub_abs_le x.2 y.2)) (by linarith [Mmin.ha]))

/-- Concrete reflected minimality with differentiability and integrability
supplied by the Lipschitz admissibility bounds. -/
theorem evenReflect_minimality_of_classical1D {a : ℝ} (Mmin : Ch44MinimizerAt a)
    (hPS : Classical1DPolyaSzegoDirichlet) {V : ℝ × ℝ → ℝ}
    (hVc : ConvexOn ℝ closedReflectedSquare V) {L : ℝ}
    (hL : 0 ≤ L)
    (hVl : ∀ x ∈ closedReflectedSquare, ∀ y ∈ closedReflectedSquare,
      |V x - V y| ≤ L * (|x.1 - y.1| + |x.2 - y.2|))
    (hVo : ∀ x ∈ closedReflectedSquare, (a + 1) * (|x.1| + |x.2|) ≤ V x) :
    reflectedEnergyD (evenReflect (inwardTransform a Mmin.v)) ≤ reflectedEnergyD V := by
  have hv := lipschitzOnWith_of_coordinate_lipschitz hL hVl
  obtain ⟨_, hu⟩ := exists_square_lipschitzOnWith Mmin.hLip
  have hw := lipschitzOnWith_of_coordinate_lipschitz (show 0 ≤ a + 1 by linarith [Mmin.ha])
    (reflected_model_data Mmin hPS).2.2
  have hQ (s₁ s₂ : Bool) : IntegrableOn (rcIntegrand 0 (V ∘ signReflectHomeo s₁ s₂))
      unitOpenSquare volume := by
    have hmap : MapsTo (signReflectHomeo s₁ s₂) unitClosedSquare closedReflectedSquare := by
      intro x hx
      cases s₁ <;> cases s₂ <;> dsimp [signReflectHomeo] <;>
        exact ⟨⟨by linarith [hx.1.1, hx.1.2], by linarith [hx.1.1, hx.1.2]⟩,
          ⟨by linarith [hx.2.1, hx.2.2], by linarith [hx.2.1, hx.2.2]⟩⟩
    have hlip : ∀ x ∈ unitClosedSquare, ∀ y ∈ unitClosedSquare,
        |(V ∘ signReflectHomeo s₁ s₂) x - (V ∘ signReflectHomeo s₁ s₂) y| ≤
          L * (|x.1 - y.1| + |x.2 - y.2|) := by
      intro x hx y hy
      have h := hVl _ (hmap hx) _ (hmap hy)
      have hn (u v : ℝ) : |-u - -v| = |u - v| := by rw [show -u - -v = -(u - v) by ring, abs_neg]
      cases s₁ <;> cases s₂ <;> dsimp [signReflectHomeo] at h ⊢ <;>
        simpa only [hn] using h
    exact rc_integrable_of_lipschitz (lipschitzOnWith_of_coordinate_lipschitz hL hlip) 0
  have hd {F : ℝ × ℝ → ℝ} {K : ℝ≥0} (hF : LipschitzOnWith K F closedReflectedSquare) :
      ∀ᵐ x ∂(volume.restrict reflectedSquare), DifferentiableAt ℝ F x :=
    ae_differentiableAt_on_open (isOpen_Ioo.prod isOpen_Ioo) (hF.mono (openBox_subset_closedBox (-1) 1))
  exact (evenReflect_real_integral_minimality Mmin hVc hv.continuousOn ⟨L, hL, hVl⟩ hVo
    (hd hv) (rc_integrable_of_lipschitz hv 0) hQ
    (ae_differentiableAt_on_open (isOpen_Ioo.prod isOpen_Ioo)
      (hu.mono (openBox_subset_closedBox 0 1)))
    (rc_integrable_of_lipschitz hu a) (hd hw) (rc_integrable_of_lipschitz hw 0)).2

/-- Coordinates parallel and perpendicular to a Euclidean unit vector. -/
def liftFrame (x₀ n : ℝ × ℝ) (hn : sqNorm2D n = 1) : (ℝ × ℝ) ≃ₜ (ℝ × ℝ) where
  toFun x := (x₀.1 + x.1 * n.1 - x.2 * n.2, x₀.2 + x.1 * n.2 + x.2 * n.1)
  invFun y := ((y.1 - x₀.1) * n.1 + (y.2 - x₀.2) * n.2,
    -(y.1 - x₀.1) * n.2 + (y.2 - x₀.2) * n.1)
  left_inv x := by
    change n.1 ^ 2 + n.2 ^ 2 = 1 at hn
    apply Prod.ext
    · dsimp; linear_combination x.1 * hn
    · dsimp; linear_combination x.2 * hn
  right_inv y := by
    change n.1 ^ 2 + n.2 ^ 2 = 1 at hn
    apply Prod.ext
    · dsimp; linear_combination (y.1 - x₀.1) * hn
    · dsimp; linear_combination (y.2 - x₀.2) * hn
  continuous_toFun := by fun_prop
  continuous_invFun := by fun_prop

/-- The directional derivative expressed in the frame used for slicing. -/
noncomputable def liftFrameDerivative (w : ℝ × ℝ → ℝ) (x₀ n : ℝ × ℝ)
    (hn : sqNorm2D n = 1) (x : ℝ × ℝ) : ℝ :=
  fderiv ℝ w (liftFrame x₀ n hn x) n

/-- Generic analysis inputs for the reflected square. The FTC statements
apply to every Lipschitz function, with arbitrary weights or rotated
intervals. The support existence field concerns the given convex function. -/
structure Ch44GenericAnalysisInputs (W : ℝ × ℝ → ℝ) : Prop where
  hSubgradient : ConvexOn ℝ reflectedSquare W →
    ∀ x ∈ reflectedSquare, ∃ p : ℝ × ℝ, IsSubgrad2D reflectedSquare W x p
  hFrameVolume : ∀ (x₀ n : ℝ × ℝ) (hn : sqNorm2D n = 1),
    MeasurePreserving (liftFrame x₀ n hn) volume volume
  hRotatedFTC : ∀ (w : ℝ × ℝ → ℝ) (K : ℝ≥0), LipschitzOnWith K w closedReflectedSquare →
    ∀ (x₀ n : ℝ × ℝ) (hn : sqNorm2D n = 1), ∀ᵐ z : ℝ ∂volume,
      ∀ s t : ℝ, s ≤ t → (∀ u ∈ Icc s t, liftFrame x₀ n hn (u, z) ∈ reflectedSquare) →
        let G := fun u => liftFrameDerivative w x₀ n hn (u, z)
        w (liftFrame x₀ n hn (t, z)) - w (liftFrame x₀ n hn (s, z)) = ∫ u in s..t, G u ∧
        IntervalIntegrable G volume s t ∧
        IntervalIntegrable (fun u => (G u) ^ 2) volume s t
  hSquareFTC : ∀ (w : ℝ × ℝ → ℝ) (K : ℝ≥0), LipschitzOnWith K w closedReflectedSquare →
    ∀ q : ℝ × ℝ, (∫ x in reflectedSquare, affineFlux q w x + w x) =
      3 * (∫ x in reflectedSquare, w x) +
      ((q.1 - 1) * (∫ t in Ioo (-1 : ℝ) 1, w (1, t)) +
       (-q.1 - 1) * (∫ t in Ioo (-1 : ℝ) 1, w (-1, t)) +
       (q.2 - 1) * (∫ t in Ioo (-1 : ℝ) 1, w (t, 1)) +
       (-q.2 - 1) * (∫ t in Ioo (-1 : ℝ) 1, w (t, -1)))

private theorem integral_nonnegative_bounded_support {X : Type*} [MeasurableSpace X]
    {μ : Measure X} {D S : Set X} {f : X → ℝ} {h : ℝ} (hD : MeasurableSet D)
    (hS : MeasurableSet S) (hSD : S ⊆ D) (hSf : μ S ≠ ⊤)
    (hi : IntegrableOn f D μ)
    (hf : ∀ x ∈ D, 0 ≤ f x ∧ f x ≤ h)
    (hs : ∀ x ∈ D, 0 < f x → x ∈ S) :
    0 ≤ (∫ x in D, f x ∂μ) ∧ (∫ x in D, f x ∂μ) ≤ h * (μ S).toReal := by
  have hiS : IntegrableOn (S.indicator (fun _ : X => h)) D μ :=
    (integrable_indicator_iff hS).mpr (by
      unfold IntegrableOn
      rw [Measure.restrict_restrict hS, inter_eq_left.mpr hSD]
      exact (integrableOn_const hSf : IntegrableOn (fun _ : X => h) S μ))
  have heq : (∫ x in D, S.indicator (fun _ : X => h) x ∂μ) = h * (μ S).toReal := by
    rw [integral_indicator hS, Measure.restrict_restrict hS, inter_eq_left.mpr hSD, setIntegral_const]
    rw [smul_eq_mul, mul_comm]
    rfl
  refine ⟨setIntegral_nonneg hD (fun x hx => (hf x hx).1), ?_⟩
  rw [← heq]
  apply integral_mono_ae hi hiS
  filter_upwards [ae_restrict_mem hD] with x hx
  by_cases hxs : x ∈ S
  · simpa [indicator_of_mem hxs] using (hf x hx).2
  · rw [indicator_of_notMem hxs]
    exact not_lt.mp (fun hp => hxs (hs x hx hp))

private theorem affine_lift_cap_on_closed {w : ℝ × ℝ → ℝ}
    (hw : ContinuousOn w closedReflectedSquare) {h : ℝ}
    (hcap : ∀ y ∈ reflectedSquare, w y ≤ h) : ∀ y ∈ closedReflectedSquare, w y ≤ h := by
  have hclosure : closure reflectedSquare = closedReflectedSquare := by
    unfold reflectedSquare closedReflectedSquare
    rw [closure_prod_eq, closure_Ioo (by norm_num : (-1 : ℝ) ≠ 1)]
  have hclosed := hw.preimage_isClosed_of_isClosed (isClosed_Icc.prod isClosed_Icc) (isClosed_Iic (a := h))
  have hsub := closure_minimal
    (show reflectedSquare ⊆ closedReflectedSquare ∩ w ⁻¹' Iic h from
      fun x hx => ⟨openBox_subset_closedBox (-1) 1 hx, hcap x hx⟩) hclosed
  rw [hclosure] at hsub
  exact fun x hx => (hsub hx).2

private theorem affine_lift_first_variation_bound {W P ℓ : ℝ × ℝ → ℝ} {K : ℝ≥0}
    (hAna : Ch44GenericAnalysisInputs W) {q : ℝ × ℝ} {h M : ℝ}
    (hw : LipschitzOnWith K (liftBump W P ℓ) closedReflectedSquare)
    (hcap : ∀ x ∈ reflectedSquare, liftBump W P ℓ x ≤ h)
    (hS : IsOpen (liftSection W P ℓ))
    (hq₁ : |q.1| ≤ M) (hq₂ : |q.2| ≤ M)
    (hE : dirichletEnergyD (liftBump W P ℓ) ≤
      ∫ x in reflectedSquare, affineFlux q (liftBump W P ℓ) x + liftBump W P ℓ x) :
    dirichletEnergyD (liftBump W P ℓ) ≤
      3 * h * (volume (liftSection W P ℓ)).toReal + max (M - 1) 0 * h *
        faceSupportLength (liftBump W P ℓ) := by
  let w := liftBump W P ℓ
  let S := liftSection W P ℓ
  have hw₀ (x) : 0 ≤ w x := le_max_right _ _
  have hwS (x : ℝ × ℝ) (hx : x ∈ reflectedSquare) (hpos : 0 < w x) : x ∈ S := by
    have := (lt_max_iff.mp hpos).resolve_right (lt_irrefl _)
    exact ⟨hx, by linarith⟩
  have hmass := (integral_nonnegative_bounded_support
    (μ := volume) (isOpen_Ioo.prod isOpen_Ioo).measurableSet hS.measurableSet
    (show S ⊆ reflectedSquare from fun _ hx => hx.1)
    (ne_top_of_le_ne_top ((isCompact_Icc.prod isCompact_Icc).measure_lt_top.ne)
      (measure_mono (show S ⊆ closedReflectedSquare from
        fun _ hx => openBox_subset_closedBox (-1) 1 hx.1)))
    (openBox_integrable_data hw (H := fun t => t.2.1) continuous_snd.fst)
    (fun x hx => ⟨hw₀ x, hcap x hx⟩) hwS).2
  change (∫ x in reflectedSquare, w x) ≤ h * (volume S).toReal at hmass
  have hwC := affine_lift_cap_on_closed hw.continuousOn hcap
  have hface (f : ℝ → ℝ × ℝ) (hf : Continuous f)
      (hMap : MapsTo f (Icc (-1 : ℝ) 1) closedReflectedSquare) :
      0 ≤ (∫ t in Ioo (-1 : ℝ) 1, w (f t)) ∧
      (∫ t in Ioo (-1 : ℝ) 1, w (f t)) ≤
        h * (volume {t ∈ Ioo (-1 : ℝ) 1 | 0 < w (f t)}).toReal := by
    have hc := hw.continuousOn.comp hf.continuousOn hMap
    have hOpen : IsOpen {t ∈ Ioo (-1 : ℝ) 1 | 0 < w (f t)} :=
      (hc.mono Ioo_subset_Icc_self).isOpen_inter_preimage isOpen_Ioo (isOpen_Ioi (a := 0))
    exact integral_nonnegative_bounded_support isOpen_Ioo.measurableSet hOpen.measurableSet
      (fun _ hx => hx.1) (ne_top_of_le_ne_top isCompact_Icc.measure_lt_top.ne
        (measure_mono (fun _ hx => Ioo_subset_Icc_self hx.1)))
      ((hc.integrableOn_compact isCompact_Icc).mono_set Ioo_subset_Icc_self)
      (fun x hx => ⟨hw₀ _, hwC _ (hMap (Ioo_subset_Icc_self hx))⟩) (fun _ hx hp => ⟨hx, hp⟩)
  have e := hface (fun t => (1, t)) (continuous_const.prodMk continuous_id)
    (fun _ ht => ⟨⟨by norm_num, le_rfl⟩, ht⟩)
  have b := hface (fun t => (-1, t)) (continuous_const.prodMk continuous_id)
    (fun _ ht => ⟨⟨le_rfl, by norm_num⟩, ht⟩)
  have n := hface (fun t => (t, 1)) (continuous_id.prodMk continuous_const)
    (fun _ ht => ⟨ht, ⟨by norm_num, le_rfl⟩⟩)
  have s := hface (fun t => (t, -1)) (continuous_id.prodMk continuous_const)
    (fun _ ht => ⟨ht, ⟨le_rfl, by norm_num⟩⟩)
  let c := max (M - 1) 0
  have hc : 0 ≤ c := le_max_right _ _
  have hterm (k I B : ℝ) (hk : k ≤ c) (hi : 0 ≤ I) (hb : I ≤ h * B) : k * I ≤ c * h * B :=
    (mul_le_mul_of_nonneg_right hk hi).trans (by rw [mul_assoc]; exact mul_le_mul_of_nonneg_left hb hc)
  have he := hterm _ _ _ ((sub_le_sub_right ((le_abs_self _).trans hq₁) 1).trans (le_max_left _ _)) e.1 e.2
  have hb := hterm _ _ _ ((sub_le_sub_right ((neg_le_abs _).trans hq₁) 1).trans (le_max_left _ _)) b.1 b.2
  have hn := hterm _ _ _ ((sub_le_sub_right ((le_abs_self _).trans hq₂) 1).trans (le_max_left _ _)) n.1 n.2
  have hs := hterm _ _ _ ((sub_le_sub_right ((neg_le_abs _).trans hq₂) 1).trans (le_max_left _ _)) s.1 s.2
  refine hE.trans ?_
  change (∫ x in reflectedSquare, affineFlux q w x + w x) ≤
    3 * h * (volume S).toReal + c * h * faceSupportLength w
  rw [hAna.hSquareFTC w K hw q]
  unfold faceSupportLength
  nlinarith only [hmass, he, hb, hn, hs]

private theorem directional_grad_sq_le (w : ℝ × ℝ → ℝ) (x n : ℝ × ℝ)
    (hn : sqNorm2D n = 1) : fderiv ℝ w x n ^ 2 ≤ sqNorm2D (grad2D w x) := by
  have hsplit : n = n.1 • ((1, 0) : ℝ × ℝ) + n.2 • ((0, 1) : ℝ × ℝ) := by
    ext <;> simp
  have heq : fderiv ℝ w x n =
      n.1 * (grad2D w x).1 + n.2 * (grad2D w x).2 := by
    calc
      _ = fderiv ℝ w x (n.1 • ((1, 0) : ℝ × ℝ) + n.2 • ((0, 1) : ℝ × ℝ)) :=
        congrArg (fderiv ℝ w x) hsplit
      _ = _ := by simp only [map_add, map_smul, smul_eq_mul, grad2D]
  rw [heq]
  unfold sqNorm2D at hn ⊢
  nlinarith only [sq_nonneg (n.2 * (grad2D w x).1 - n.1 * (grad2D w x).2),
    congrArg (fun t : ℝ => t * ((grad2D w x).1 ^ 2 + (grad2D w x).2 ^ 2)) hn]

/-- The inner half-dilation provides one height-to-zero segment for almost
every line in its transverse projection. -/
theorem liftSection_rotated_slice_bound {W P ℓ : ℝ × ℝ → ℝ} {K : ℝ≥0}
    (hAna : Ch44GenericAnalysisInputs W) {x₀ n : ℝ × ℝ} {h r d : ℝ}
    (hn : sqNorm2D n = 1) (hh : 0 < h) (hr : 0 < r) (hrd : r < d / 4)
    (hx₀ : x₀ ∈ reflectedSquare)
    (hBall : ∀ y : ℝ × ℝ, sqNorm2D (y.1 - x₀.1, y.2 - x₀.2) < d ^ 2 → y ∈ reflectedSquare)
    (hw : LipschitzOnWith K (liftBump W P ℓ) closedReflectedSquare)
    (hConc : ConcaveOn ℝ reflectedSquare (fun y => P y + ℓ y - W y))
    (hcenter : P x₀ + ℓ x₀ - W x₀ = h / 2)
    (hS : IsOpen (liftSection W P ℓ))
    (hslab : ∀ y ∈ liftSection W P ℓ,
      -r < (y.1 - x₀.1) * n.1 + (y.2 - x₀.2) * n.2 ∧
      (y.1 - x₀.1) * n.1 + (y.2 - x₀.2) * n.2 < r) :
    (volume (liftSection W P ℓ)).toReal * h ^ 2 ≤
      128 * r ^ 2 * dirichletEnergyD (liftBump W P ℓ) := by
  let w := liftBump W P ℓ
  let S := liftSection W P ℓ
  let e := liftFrame x₀ n hn
  let T := e ⁻¹' (AffineMap.homothety x₀ (1 / 2 : ℝ) '' S)
  let D := e ⁻¹' reflectedSquare
  let G := liftFrameDerivative w x₀ n hn
  have hOpen : IsOpen reflectedSquare := isOpen_Ioo.prod isOpen_Ioo
  have hmp : MeasurePreserving e volume volume := hAna.hFrameVolume x₀ n hn
  have hhalf (x : ℝ × ℝ) :
      AffineMap.homothety x₀ (1 / 2 : ℝ) x = (1 / 2 : ℝ) • x₀ + (1 / 2 : ℝ) • x := by
    rw [AffineMap.homothety_apply]
    change (1 / 2 : ℝ) • (x - x₀) + x₀ = _
    apply Prod.ext <;> simp [Prod.smul_fst, Prod.smul_snd, smul_eq_mul] <;> ring
  let H : (ℝ × ℝ) ≃ₜ (ℝ × ℝ) := {
    toFun := fun x => ((x₀.1 + x.1) / 2, (x₀.2 + x.2) / 2)
    invFun := fun y => (2 * y.1 - x₀.1, 2 * y.2 - x₀.2)
    left_inv := fun _ => by apply Prod.ext <;> dsimp <;> ring
    right_inv := fun _ => by apply Prod.ext <;> dsimp <;> ring
    continuous_toFun := by fun_prop
    continuous_invFun := by fun_prop }
  have hH : ⇑H = AffineMap.homothety x₀ (1 / 2 : ℝ) := by
    funext x
    rw [hhalf]
    apply Prod.ext <;> simp [H, Prod.smul_fst, Prod.smul_snd, smul_eq_mul] <;> ring
  have hHalfOpen : IsOpen (AffineMap.homothety x₀ (1 / 2 : ℝ) '' S) := by
    rw [← hH]
    exact H.isOpenMap _ hS
  have hinner {x : ℝ × ℝ} (hx : x ∈ S) :
      AffineMap.homothety x₀ (1 / 2 : ℝ) x ∈ reflectedSquare := by
    rw [hhalf]
    exact hConc.1 hx₀ hx.1 (by norm_num) (by norm_num) (by norm_num)
  have hmid {x : ℝ × ℝ} (hx : x ∈ S) :
      h / 4 ≤ w (AffineMap.homothety x₀ (1 / 2 : ℝ) x) := by
    have hc := hConc.2 hx₀ hx.1 (show (0 : ℝ) ≤ 1 / 2 by norm_num)
      (show (0 : ℝ) ≤ 1 / 2 by norm_num) (by norm_num)
    rw [← hhalf] at hc
    have hxg : 0 < P x + ℓ x - W x := by linarith [hx.2]
    have hb : P (AffineMap.homothety x₀ (1 / 2 : ℝ) x) +
        ℓ (AffineMap.homothety x₀ (1 / 2 : ℝ) x) -
        W (AffineMap.homothety x₀ (1 / 2 : ℝ) x) ≤ w (AffineMap.homothety x₀ (1 / 2 : ℝ) x) :=
      le_max_left _ _
    simp only [smul_eq_mul] at hc
    linarith
  have hproj (x : ℝ × ℝ) :
      (e.symm (AffineMap.homothety x₀ (1 / 2 : ℝ) x)).1 =
        ((x.1 - x₀.1) * n.1 + (x.2 - x₀.2) * n.2) / 2 := by
    rw [hhalf]
    change (((1 / 2) * x₀.1 + (1 / 2) * x.1) - x₀.1) * n.1 +
      (((1 / 2) * x₀.2 + (1 / 2) * x.2) - x₀.2) * n.2 = _
    ring
  have hwidth : T ⊆ Icc (-r / 2) (r / 2) ×ˢ (Prod.snd '' T) := by
    intro y hy
    have hy' : e y ∈ AffineMap.homothety x₀ (1 / 2 : ℝ) '' S := hy
    obtain ⟨x, hx, he⟩ := hy'
    have he' : y = e.symm (AffineMap.homothety x₀ (1 / 2 : ℝ) x) := by
      rw [he, e.symm_apply_apply]
    refine ⟨?_, ⟨y, hy, rfl⟩⟩
    have := hslab x hx
    rw [he', hproj]
    exact ⟨by linarith [this.1], by linarith [this.2]⟩
  have hTsub : T ⊆ e.symm '' closedReflectedSquare := by
    rintro y ⟨x, hx, he⟩
    exact ⟨_, openBox_subset_closedBox (-1) 1 (hinner hx), he ▸ e.symm_apply_apply y⟩
  have hfin : volume (Prod.snd '' T) ≠ ⊤ :=
    ne_top_of_le_ne_top (((isCompact_Icc.prod isCompact_Icc).image
      e.symm.continuous).image continuous_snd).measure_lt_top.ne
      (measure_mono (image_mono hTsub))
  have hVol : (volume S).toReal / 4 ≤ (volume T).toReal := by
    have hhaar : (volume : Measure (ℝ × ℝ)).IsAddHaarMeasure :=
      MeasureTheory.Measure.prod.instIsAddHaarMeasure (volume : Measure ℝ) (volume : Measure ℝ)
    change (volume S).toReal / 4 ≤ (volume (e ⁻¹' (AffineMap.homothety x₀ (1 / 2 : ℝ) '' S))).toReal
    rw [hmp.measure_preimage hHalfOpen.measurableSet.nullMeasurableSet,
      Measure.addHaar_image_homothety, Module.finrank_prod,
      Module.finrank_self, ENNReal.toReal_mul, ENNReal.toReal_ofReal (abs_nonneg _)]
    norm_num
    linarith
  have iG₀ : IntegrableOn (fun x => fderiv ℝ w x n ^ 2) reflectedSquare volume := by
    have iE : IntegrableOn (fun x => sqNorm2D (grad2D w x)) reflectedSquare volume :=
      openBox_integrable_data hw (H := fun t => t.2.2.1 ^ 2 + t.2.2.2 ^ 2) (by fun_prop)
    apply iE.mono' ((measurable_eval_fderiv w n).pow_const 2).aestronglyMeasurable
    exact Eventually.of_forall fun x => by
      rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
      exact directional_grad_sq_le w x n hn
  have iG : IntegrableOn (fun x => G x ^ 2) D volume :=
    (hmp.integrableOn_comp_preimage e.measurableEmbedding).mpr iG₀
  have hE : (∫ x in D, G x ^ 2) ≤ dirichletEnergyD w := by
    have he := (hmp.restrict_preimage_emb e.measurableEmbedding reflectedSquare).integral_comp
      e.measurableEmbedding (fun x => fderiv ℝ w x n ^ 2)
    change (∫ x in D, G x ^ 2) = ∫ x in reflectedSquare, fderiv ℝ w x n ^ 2 at he
    rw [he]
    exact integral_mono iG₀
      (openBox_integrable_data hw (H := fun t => t.2.2.1 ^ 2 + t.2.2.2 ^ 2) (by fun_prop))
      (fun x => directional_grad_sq_le w x n hn)
  apply rotated_slice_energy_bound (w := w ∘ e) hh hr (hOpen.preimage e.continuous).measurableSet
    hwidth hfin hVol iG hE
  have hJmeas : MeasurableSet (Prod.snd '' T) :=
    (isOpenMap_snd _ (hHalfOpen.preimage e.continuous)).measurableSet
  filter_upwards [ae_mono (Measure.restrict_le_self (s := Prod.snd '' T))
    (hAna.hRotatedFTC w K hw x₀ n hn), ae_restrict_mem hJmeas] with z hz hj
  obtain ⟨y, hy, rfl⟩ := hj
  have hy' : e y ∈ AffineMap.homothety x₀ (1 / 2 : ℝ) '' S := hy
  obtain ⟨x, hx, hex⟩ := hy'
  have hsy := (hwidth hy).1
  have hs₀ : -r ≤ y.1 := by linarith [hsy.1]
  have hs₁ : y.1 ≤ r := by linarith [hsy.2]
  have hseg : ∀ u ∈ Icc y.1 r, e (u, y.2) ∈ reflectedSquare := by
    intro u hu
    let b := (x₀.1 + 2 * (u - y.1) * n.1, x₀.2 + 2 * (u - y.1) * n.2)
    have hclear : 2 * (u - y.1) < d := by linarith [hu.2, hsy.1]
    have hb : b ∈ reflectedSquare := hBall b (by
      have hsq : sqNorm2D (b.1 - x₀.1, b.2 - x₀.2) = (2 * (u - y.1)) ^ 2 := by
        have hn' : n.1 ^ 2 + n.2 ^ 2 = 1 := hn
        dsimp [b, sqNorm2D]
        linear_combination (2 * (u - y.1)) ^ 2 * hn'
      rw [hsq]
      nlinarith [hu.1])
    have hcomb : e (u, y.2) = (1 / 2 : ℝ) • b + (1 / 2 : ℝ) • x := by
      have h₁ := congrArg Prod.fst hex.symm
      have h₂ := congrArg Prod.snd hex.symm
      rw [hhalf] at h₁ h₂
      change x₀.1 + y.1 * n.1 - y.2 * n.2 = (1 / 2) * x₀.1 + (1 / 2) * x.1 at h₁
      change x₀.2 + y.1 * n.2 + y.2 * n.1 = (1 / 2) * x₀.2 + (1 / 2) * x.2 at h₂
      apply Prod.ext
      · change x₀.1 + u * n.1 - y.2 * n.2 = (1 / 2) * b.1 + (1 / 2) * x.1
        dsimp [b]; linear_combination h₁
      · change x₀.2 + u * n.2 + y.2 * n.1 = (1 / 2) * b.2 + (1 / 2) * x.2
        dsimp [b]; linear_combination h₂
    rw [hcomb]
    exact hConc.1 hb hx.1 (by norm_num) (by norm_num) (by norm_num)
  have hz₀ : w (e (r, y.2)) = 0 := by
    apply le_antisymm _ (le_max_right _ _)
    by_contra! hp
    have hA : W (e (r, y.2)) - P (e (r, y.2)) < ℓ (e (r, y.2)) := by
      have := (lt_max_iff.mp hp).resolve_right (lt_irrefl _)
      linarith
    have h := (hslab _ ⟨hseg r ⟨hs₁, le_rfl⟩, hA⟩).2
    have heq := congrArg Prod.fst (e.symm_apply_apply (r, y.2))
    change ((e (r, y.2)).1 - x₀.1) * n.1 + ((e (r, y.2)).2 - x₀.2) * n.2 = r at heq
    linarith
  have hei := hmid hx
  rw [hex] at hei
  exact ⟨y.1, hs₀, hs₁, hei, hz₀,
    fun u hu => hseg u (Ioo_subset_Icc_self hu), hz y.1 r hs₁ hseg⟩

private theorem affine_coordinate_lipschitz (b : ℝ) (q : ℝ × ℝ) :
    ∀ x y : ℝ × ℝ, |(b + q.1 * x.1 + q.2 * x.2) - (b + q.1 * y.1 + q.2 * y.2)| ≤
      (|q.1| + |q.2|) * (|x.1 - y.1| + |x.2 - y.2|) := by
  intro x y
  rw [show (b + q.1 * x.1 + q.2 * x.2) - (b + q.1 * y.1 + q.2 * y.2) =
    q.1 * (x.1 - y.1) + q.2 * (x.2 - y.2) by ring]
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul, abs_mul]
  nlinarith only [mul_nonneg (abs_nonneg q.1) (abs_nonneg (x.2 - y.2)),
    mul_nonneg (abs_nonneg q.2) (abs_nonneg (x.1 - y.1))]

/-- An affine lift chosen by compact maximization supplies both analytic
estimates on the same section and bump. -/
theorem ch44_squareFTCAndSliceAnalysis_of_generic {W : ℝ × ℝ → ℝ} {M : ℝ}
    (hM : 0 ≤ M) (hc : ConvexOn ℝ closedReflectedSquare W)
    (hl : ∀ x ∈ closedReflectedSquare, ∀ y ∈ closedReflectedSquare,
      |W x - W y| ≤ M * (|x.1 - y.1| + |x.2 - y.2|))
    (ho : ∀ x ∈ closedReflectedSquare, M * (|x.1| + |x.2|) ≤ W x)
    (hmin : ∀ V : ℝ × ℝ → ℝ, ConvexOn ℝ closedReflectedSquare V →
      (∃ L : ℝ, 0 ≤ L ∧ ∀ x ∈ closedReflectedSquare, ∀ y ∈ closedReflectedSquare,
        |V x - V y| ≤ L * (|x.1 - y.1| + |x.2 - y.2|)) →
      (∀ x ∈ closedReflectedSquare, M * (|x.1| + |x.2|) ≤ V x) →
      reflectedEnergyD W ≤ reflectedEnergyD V)
    (hAna : Ch44GenericAnalysisInputs W) : Ch44SquareFTCAndSliceAnalysis W M := by
  constructor
  intro x₀ hx₀ d hd hBall p hp r hr hrd P h hh
  have hDC : reflectedSquare ⊆ closedReflectedSquare := openBox_subset_closedBox (-1) 1
  have hCV : ConvexOn ℝ reflectedSquare W := hc.subset hDC ((convex_Ioo _ _).prod (convex_Ioo _ _))
  have hWL := lipschitzOnWith_of_coordinate_lipschitz hM hl
  obtain ⟨n, hn, hxMax⟩ := exists_sphere_maximizer_of_support hCV (hWL.continuousOn.mono hDC)
    hp hr (show r < d by linarith) hBall
  let xₛ := (x₀.1 + r * n.1, x₀.2 + r * n.2)
  have hxₛ : xₛ ∈ reflectedSquare := hBall xₛ (by
    have he : sqNorm2D (xₛ.1 - x₀.1, xₛ.2 - x₀.2) = r ^ 2 := by
      dsimp [xₛ, sqNorm2D] at *
      linear_combination r ^ 2 * hn
    rw [he]
    nlinarith)
  obtain ⟨g, hg⟩ := hAna.hSubgradient hCV xₛ hxₛ
  have hWit := concrete_affine_lift_witness hd hr hrd hh hx₀ hBall hp
    (fun y hy z hz => hl y (hDC hy) z (hDC hz)) hn hxMax hg
  obtain ⟨_, _, _, hq₁, hq₂, hslab, hcap, _, hS, _, _⟩ := hWit
  let ℓ := liftAffine x₀ n h r
  let w := liftBump W P ℓ
  let A := fun y => P y + ℓ y
  let q := (p.1 + (h / (2 * r)) * n.1, p.2 + (h / (2 * r)) * n.2)
  let b := A (0, 0)
  have hAeq (x : ℝ × ℝ) : A x = b + q.1 * x.1 + q.2 * x.2 := by
    dsimp [A, b, q, P, ℓ, liftAffine]
    ring
  have hAc : ConvexOn ℝ closedReflectedSquare A := by
    refine ⟨hc.1, fun x hx y hy α β hα hβ hab => ?_⟩
    rw [hAeq (α • x + β • y), hAeq x, hAeq y]
    change b + q.1 * (α * x.1 + β * y.1) + q.2 * (α * x.2 + β * y.2) ≤
      α * (b + q.1 * x.1 + q.2 * x.2) + β * (b + q.1 * y.1 + q.2 * y.2)
    have hm := congrArg (fun t : ℝ => t * b) hab
    nlinarith only [hm]
  have hAa : ConcaveOn ℝ closedReflectedSquare A := by
    refine ⟨hc.1, fun x _ y _ α β _ _ hab => ?_⟩
    rw [hAeq (α • x + β • y), hAeq x, hAeq y]
    change α * (b + q.1 * x.1 + q.2 * x.2) + β * (b + q.1 * y.1 + q.2 * y.2) ≤
      b + q.1 * (α * x.1 + β * y.1) + q.2 * (α * x.2 + β * y.2)
    have hm := congrArg (fun t : ℝ => t * b) hab
    nlinarith only [hm]
  have hAd (x) : HasFDerivAt A
      (q.1 • ContinuousLinearMap.fst ℝ ℝ ℝ + q.2 • ContinuousLinearMap.snd ℝ ℝ ℝ) x := by
    have h₁ := ((ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt (x := x)).const_mul q.1
    have h₂ := ((ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt (x := x)).const_mul q.2
    rw [show A = (fun y => b + q.1 * y.1 + q.2 * y.2) from funext hAeq]
    exact (h₁.const_add b).add h₂
  have hAL := lipschitzOnWith_of_coordinate_lipschitz (add_nonneg (abs_nonneg q.1) (abs_nonneg q.2))
    (F := A) (S := closedReflectedSquare) (fun x _ y _ => by
      rw [hAeq x, hAeq y]
      exact affine_coordinate_lipschitz b q x y)
  have hWLift := lift_lipschitz hWL hAL
  have hvar (t : ℝ) (ht : 0 < t) (ht₁ : t ≤ 1) :
      reflectedEnergyD W ≤ reflectedEnergyD (fun y => W y + t * max (A y - W y) 0) := by
    let V := fun y => W y + t * w y
    have hVeq : V = (fun y => (1 - t) • W y) + (fun y => t • max (W y) (A y)) := by
      funext y
      change W y + t * max (A y - W y) 0 = (1 - t) * W y + t * max (W y) (A y)
      rcases le_total (A y) (W y) with h | h
      · rw [max_eq_right (sub_nonpos.mpr h), max_eq_left h]; ring
      · rw [max_eq_left (sub_nonneg.mpr h), max_eq_right h]; ring
    change reflectedEnergyD W ≤ reflectedEnergyD V
    apply hmin V
    · rw [hVeq]
      exact (hc.smul (sub_nonneg.mpr ht₁)).add ((hc.sup hAc).smul ht.le)
    · obtain ⟨C, hC⟩ := (show ∃ C : ℝ≥0, LipschitzOnWith C w closedReflectedSquare from ⟨_, hWLift⟩)
      refine ⟨M + t * C, by positivity, fun x hx y hy => ?_⟩
      have hwxy := hC.dist_le_mul x hx y hy
      rw [Real.dist_eq, Prod.dist_eq, Real.dist_eq, Real.dist_eq] at hwxy
      have hb : |w x - w y| ≤ C * (|x.1 - y.1| + |x.2 - y.2|) :=
        hwxy.trans (mul_le_mul_of_nonneg_left
          (max_le (le_add_of_nonneg_right (abs_nonneg _)) (le_add_of_nonneg_left (abs_nonneg _))) C.coe_nonneg)
      change |W x + t * w x - (W y + t * w y)| ≤ _
      rw [show W x + t * w x - (W y + t * w y) = W x - W y + t * (w x - w y) by ring]
      refine (abs_add_le _ _).trans ?_
      rw [abs_mul, abs_of_pos ht, add_mul, mul_assoc]
      exact add_le_add (hl x hx y hy) (mul_le_mul_of_nonneg_left hb ht.le)
    · intro y hy
      exact (ho y hy).trans (le_add_of_nonneg_right (mul_nonneg ht.le (le_max_right _ _)))
  have hE := dirichletEnergyD_le_first_variation_of_lift hWL hAd hAL hvar
  have hcenter' : A x₀ - W x₀ = h / 2 := by
    dsimp [A, P, ℓ, liftAffine]
    field_simp
    ring
  have hconc : ConcaveOn ℝ reflectedSquare (fun y => P y + ℓ y - W y) :=
    (hAa.sub hc).subset hDC hCV.1
  refine ⟨n, g, hn, hxMax, hg, ?_, ?_⟩
  · exact affine_lift_first_variation_bound hAna hWLift (fun y hy => (hcap y hy).2) hS hq₁ hq₂ hE
  · exact liftSection_rotated_slice_bound hAna hn hh hr hrd hx₀ hBall hWLift hconc hcenter' hS hslab

/-- The classical rearrangement and generic analytic inputs give the
quadratic support bound (`128(3 + 2a/d)`; note `32(3 + 2a/d)` suffices mathematically) and the derivative at each interior point with clearance
`d`, for every nonnegative economic parameter. -/
theorem ch44_upper_boundary_c11_fderiv_sharp_of_classical_inputs
    {a d : ℝ} (Mmin : Ch44MinimizerAt a) (hPS : Classical1DPolyaSzegoDirichlet)
    (hAna : Ch44GenericAnalysisInputs (evenReflect (inwardTransform a Mmin.v)))
    {x₀ : ℝ × ℝ} (hx₀ : x₀ ∈ reflectedSquare) (hd : 0 < d)
    (hBall : ∀ y : ℝ × ℝ, sqNorm2D (y.1 - x₀.1, y.2 - x₀.2) < d ^ 2 → y ∈ reflectedSquare) :
    let W := evenReflect (inwardTransform a Mmin.v)
    ∃ p : ℝ × ℝ, IsSubgrad2D reflectedSquare W x₀ p ∧
      HasQuadraticSupportAt reflectedSquare W (128 * (3 + 2 * a / d)) (d / 4) x₀ p ∧
      HasFDerivAt W (p.1 • ContinuousLinearMap.fst ℝ ℝ ℝ +
        p.2 • ContinuousLinearMap.snd ℝ ℝ ℝ) x₀ := by
  intro W
  have hA : 0 ≤ a + 1 := by linarith [Mmin.ha]
  obtain ⟨hc, ho, hl⟩ := reflected_model_data Mmin hPS
  have hDC : reflectedSquare ⊆ closedReflectedSquare := openBox_subset_closedBox (-1) 1
  have hCV := hc.subset hDC ((convex_Ioo _ _).prod (convex_Ioo _ _))
  have hFTC := ch44_squareFTCAndSliceAnalysis_of_generic hA hc hl ho
    (fun V hVc ⟨_, hL, hVl⟩ hVo => evenReflect_minimality_of_classical1D Mmin hPS hVc hL hVl hVo)
    hAna
  obtain ⟨p, hp⟩ := hAna.hSubgradient hCV x₀ hx₀
  have hLip : ∀ y ∈ reflectedSquare, ∀ z ∈ reflectedSquare,
      |W y - W z| ≤ (a + 1) * (|y.1 - z.1| + |y.2 - z.2|) :=
    fun y hy z hz => hl y (hDC hy) z (hDC hz)
  have ha := Mmin.ha
  have hC : 0 ≤ 128 * (3 + 2 * a / d) := by positivity
  have hQuad : HasQuadraticSupportAt reflectedSquare W (128 * (3 + 2 * a / d)) (d / 4) x₀ p := by
    apply ch44_quadratic_growth_implies_hasQuadraticSupportAt hC (by linarith) hA
      (fun y hy => hBall y (by nlinarith)) hp hLip
    intro r hr hrd
    let P := fun y : ℝ × ℝ => W x₀ + p.1 * (y.1 - x₀.1) + p.2 * (y.2 - x₀.2)
    let h := sSup {val : ℝ | ∃ y ∈ reflectedSquare, sqNorm2D (y.1 - x₀.1, y.2 - x₀.2) < r ^ 2 ∧
      val = W y - P y}
    change h ≤ 128 * (3 + 2 * a / d) * r ^ 2
    by_cases hh : 0 < h
    · obtain ⟨n, g, hn, hxMax, hg, hE, hSlice⟩ := hFTC.hWitnessPack x₀ hx₀ d hd hBall p hp r hr hrd hh
      have hWit := concrete_affine_lift_witness hd hr hrd hh hx₀ hBall hp hLip hn hxMax hg
      have hStar := concrete_boundary_length_le_two_vol (p := p) (n := n) hd hr hh hx₀ hBall hc
        (lipschitzOnWith_of_coordinate_lipschitz hA hl).continuousOn
      have hFace : 0 ≤ faceSupportLength (liftBump W P (liftAffine x₀ n h r)) := by
        unfold faceSupportLength
        positivity
      rw [add_sub_cancel_right, max_eq_left Mmin.ha] at hE
      exact ch44_sharp_quadratic_growth_128 Mmin.ha hd hr hh
        hWit.2.2.2.2.2.2.2.2.2.2 hFace hE hStar hSlice
    · exact (not_lt.mp hh).trans (mul_nonneg hC (sq_nonneg r))
  exact ⟨p, hp, hQuad, (quadraticSupport_implies_hasFDerivAt hp hQuad).1⟩

/-- On a convex set with common clearance the same vector field gives the
Fréchet derivative and the explicit Lipschitz gradient estimate. -/
theorem ch44_upper_boundary_c11_on_convex_set_of_classical_inputs
    {a d : ℝ} (Mmin : Ch44MinimizerAt a) (hPS : Classical1DPolyaSzegoDirichlet)
    (hAna : Ch44GenericAnalysisInputs (evenReflect (inwardTransform a Mmin.v)))
    {K : Set (ℝ × ℝ)} (hK : Convex ℝ K) (hKD : K ⊆ reflectedSquare) (hd : 0 < d)
    (hBall : ∀ x ∈ K, ∀ y : ℝ × ℝ,
      sqNorm2D (y.1 - x.1, y.2 - x.2) < d ^ 2 → y ∈ reflectedSquare) :
    let W := evenReflect (inwardTransform a Mmin.v)
    let C := 128 * (3 + 2 * a / d)
    ∃ p : ℝ × ℝ → ℝ × ℝ,
      (∀ x ∈ K, HasQuadraticSupportAt reflectedSquare W C (d / 4) x (p x)) ∧
      (∀ x ∈ K, HasFDerivAt W ((p x).1 • ContinuousLinearMap.fst ℝ ℝ ℝ +
        (p x).2 • ContinuousLinearMap.snd ℝ ℝ ℝ) x) ∧
      (∀ x ∈ K, ∀ y ∈ K, euclidNorm2D (p x - p y) ≤ 2 * C * euclidNorm2D (x - y)) := by
  classical
  intro W C
  have hLocal (x : ℝ × ℝ) (hx : x ∈ K) :=
    ch44_upper_boundary_c11_fderiv_sharp_of_classical_inputs Mmin hPS hAna (hKD hx) hd (hBall x hx)
  let p := fun x => if hx : x ∈ K then (hLocal x hx).choose else 0
  have hSupport (x : ℝ × ℝ) (hx : x ∈ K) :
      IsSubgrad2D reflectedSquare W x (p x) ∧ HasQuadraticSupportAt reflectedSquare W C (d / 4) x (p x) ∧
      HasFDerivAt W ((p x).1 • ContinuousLinearMap.fst ℝ ℝ ℝ +
        (p x).2 • ContinuousLinearMap.snd ℝ ℝ ℝ) x := by
    simpa only [p, dite_eq_left hx] using (hLocal x hx).choose_spec
  exact ⟨p, fun x hx => (hSupport x hx).2.1, fun x hx => (hSupport x hx).2.2,
    quadraticSupport_implies_grad_lipschitz hK
      (fun x hx => ⟨(hSupport x hx).1, (hSupport x hx).2.1⟩)⟩

end F06FormalEconLab.Ch4_4
