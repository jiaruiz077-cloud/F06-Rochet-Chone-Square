import F06FormalEconLab.Ch2.MRZCoreDefs


namespace F06FormalEconLab.Ch2
open MeasureTheory

private theorem convex_unit_square : Convex ℝ unitClosedSquare :=
  (convex_Icc _ _).prod (convex_Icc _ _)

private theorem boundary_parameter_lower
    {b e w z : ℝ × ℝ} {u r : ℝ}
    (hb : b ∈ unitBoundary) (he : e ∈ unitClosedSquare)
    (hw : w ∈ unitOpenSquare) (hwu : w = b + u • (e - b))
    (hz : z ∈ unitClosedSquare) (hzr : z = b + r • (e - b)) : 0 ≤ r := by
  have scalar {x y w' z' : ℝ}
      (hy : y ∈ Set.Icc 0 1) (hw' : w' ∈ Set.Ioo 0 1)
      (hu : w' = x + u * (y - x)) (hz' : z' ∈ Set.Icc 0 1)
      (hr : z' = x + r * (y - x)) (hx : x = 0 ∨ x = 1) : 0 ≤ r := by
    rcases hx with rfl | rfl
    · have hy' : 0 < y := by
        rcases hy.1.eq_or_lt with h | h
        · rw [← h] at hu
          simp at hu
          exact False.elim (hw'.1.ne' hu)
        · exact h
      apply nonneg_of_mul_nonneg_left _ hy'
      linarith [hz'.1]
    · have hy' : 0 < 1 - y := by
        rcases hy.2.eq_or_lt with h | h
        · rw [h] at hu
          simp at hu
          exact False.elim (hw'.2.ne hu)
        · linarith
      apply nonneg_of_mul_nonneg_left _ hy'
      linarith [hz'.2]
  have edge : (b.1 = 0 ∨ b.1 = 1) ∨ (b.2 = 0 ∨ b.2 = 1) := by
    by_contra! h
    exact hb.2 ⟨⟨lt_of_le_of_ne hb.1.1.1 h.1.1.symm, lt_of_le_of_ne hb.1.1.2 h.1.2⟩,
      ⟨lt_of_le_of_ne hb.1.2.1 h.2.1.symm, lt_of_le_of_ne hb.1.2.2 h.2.2⟩⟩
  exact edge.elim (scalar he.1 hw.1 (congrArg Prod.fst hwu) hz.1 (congrArg Prod.fst hzr))
    (scalar he.2 hw.2 (congrArg Prod.snd hwu) hz.2 (congrArg Prod.snd hzr))

/-- Any collinear supporting contact set on `[0, 1]^2` containing an interior point and two
distinct boundary endpoints `b₁, b₂` equals `segment ℝ b₁ b₂` and the full square-line intersection. -/
theorem paid_chord_contact_eq_segment_and_line_inter
    {v : ℝ × ℝ → ℝ} {c₀ : ℝ} {p x₀ d w b₁ b₂ : ℝ × ℝ}
    (hConv : ConvexOn ℝ unitClosedSquare v)
    (hsupp : IsSupportingAffine v c₀ p)
    (hd0 : d ≠ (0, 0))
    (hline : ∀ y ∈ affineContactSet v c₀ p, ∃ t : ℝ, y = x₀ + t • d)
    (hw : w ∈ affineContactSet v c₀ p ∩ unitOpenSquare)
    (hb₁ : b₁ ∈ affineContactSet v c₀ p ∩ unitBoundary)
    (hb₂ : b₂ ∈ affineContactSet v c₀ p ∩ unitBoundary)
    (hb₁₂ : b₁ ≠ b₂) :
    affineContactSet v c₀ p = segment ℝ b₁ b₂ ∧
    affineContactSet v c₀ p = {y ∈ unitClosedSquare | ∃ t : ℝ, y = x₀ + t • d} := by
  have _ := hd0
  obtain ⟨s, hs⟩ := hline b₁ hb₁.1
  obtain ⟨t, ht⟩ := hline b₂ hb₂.1
  have hst : t - s ≠ 0 := by
    intro h
    exact hb₁₂ (by rw [hs, ht, sub_eq_zero.mp h])
  have repr (z : ℝ × ℝ) (hz : ∃ u : ℝ, z = x₀ + u • d) :
      ∃ r : ℝ, z = b₁ + r • (b₂ - b₁) := by
    obtain ⟨u, hu⟩ := hz
    refine ⟨(u - s) / (t - s), ?_⟩
    rw [hu, hs, ht]
    apply Prod.ext <;>
      simp only [Prod.fst_add, Prod.snd_add, Prod.fst_sub, Prod.snd_sub,
        Prod.smul_fst, Prod.smul_snd, smul_eq_mul] <;>
      field_simp <;> ring
  obtain ⟨rw', hrw⟩ := repr w (hline w hw.1)
  have hseg : segment ℝ b₁ b₂ ⊆ affineContactSet v c₀ p := by
    rintro z ⟨u, r, hu, hr, hur, rfl⟩
    have hz := hConv.1 hb₁.1.1 hb₂.1.1 hu hr hur
    have hlo := hsupp _ hz
    have hhi := hConv.2 hb₁.1.1 hb₂.1.1 hu hr hur
    rw [hb₁.1.2, hb₂.1.2] at hhi
    refine ⟨hz, ?_⟩
    simp only [Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul] at *
    nlinarith [congrArg (fun a : ℝ => c₀ * a) hur]
  have hfull : {y ∈ unitClosedSquare | ∃ u : ℝ, y = x₀ + u • d} ⊆
      segment ℝ b₁ b₂ := by
    intro z hz
    obtain ⟨r, hr⟩ := repr z hz.2
    rw [segment_eq_image']
    refine ⟨r, ⟨?_, ?_⟩, hr.symm⟩
    · exact boundary_parameter_lower hb₁.2 hb₂.2.1 hw.2 hrw hz.1 hr
    · have hw' : w = b₂ + (1 - rw') • (b₁ - b₂) := by
        rw [hrw]
        apply Prod.ext <;>
          simp only [Prod.fst_add, Prod.snd_add, Prod.fst_sub, Prod.snd_sub,
            Prod.smul_fst, Prod.smul_snd, smul_eq_mul] <;> ring
      have hz' : z = b₂ + (1 - r) • (b₁ - b₂) := by
        rw [hr]
        apply Prod.ext <;>
          simp only [Prod.fst_add, Prod.snd_add, Prod.fst_sub, Prod.snd_sub,
            Prod.smul_fst, Prod.smul_snd, smul_eq_mul] <;> ring
      linarith [boundary_parameter_lower hb₂.2 hb₁.2.1 hw.2 hw' hz.1 hz']
  have hsub : affineContactSet v c₀ p ⊆
      {y ∈ unitClosedSquare | ∃ u : ℝ, y = x₀ + u • d} :=
    fun y hy => ⟨hy.1, hline y hy⟩
  exact ⟨Set.Subset.antisymm (hsub.trans hfull) hseg,
    Set.Subset.antisymm hsub (hfull.trans hseg)⟩

private theorem square_mem_nhds {t : ℝ} (ht : t ∈ Set.Ioo (0 : ℝ) 1) :
    unitClosedSquare ∈ nhds (t, t) :=
  Filter.mem_of_superset ((isOpen_Ioo.prod isOpen_Ioo).mem_nhds
    (show (t, t) ∈ unitOpenSquare from ⟨ht, ht⟩))
    (fun _ ⟨⟨ha, hb⟩, ⟨hc, hd⟩⟩ => ⟨⟨ha.le, hb.le⟩, ⟨hc.le, hd.le⟩⟩)

/-- For a coordinate-symmetric convex function `v` on `[0, 1]^2` differentiable at `(t₀, t₀) ∈ (0, 1)^2`:
both partial derivatives equal `q`, diagonal derivative is `2q`, `(y ↦ v(t₀,t₀) + (q,q)⋅(y-(t₀,t₀)))`
supports `v` on `[0, 1]^2`, and any supporting affine plane contacting `(t₀, t₀)` has slope `(q, q)`. -/
theorem symmetric_diag_fderiv_and_supporting_slope
    {v : ℝ × ℝ → ℝ}
    (hConv : ConvexOn ℝ unitClosedSquare v)
    (hSymm : ∀ y ∈ unitClosedSquare, v (y.2, y.1) = v y)
    {t₀ : ℝ} (ht₀ : t₀ ∈ Set.Ioo (0 : ℝ) 1)
    (hDiff : DifferentiableAt ℝ v (t₀, t₀)) :
    let q := fderiv ℝ v (t₀, t₀) (1, 0)
    fderiv ℝ v (t₀, t₀) (0, 1) = q ∧
    fderiv ℝ v (t₀, t₀) (1, 1) = 2 * q ∧
    HasDerivAt (fun t : ℝ => v (t, t)) (2 * q) t₀ ∧
    (∀ y ∈ unitClosedSquare, v (t₀, t₀) + q * (y.1 - t₀) + q * (y.2 - t₀) ≤ v y) ∧
    (∀ (c₀ : ℝ) (p : ℝ × ℝ), IsSupportingAffine v c₀ p →
      (t₀, t₀) ∈ affineContactSet v c₀ p → p = (q, q)) := by
  let base : ℝ × ℝ := (t₀, t₀)
  let L := fderiv ℝ v base
  let q := L (1, 0)
  change L (0, 1) = q ∧ L (1, 1) = 2 * q ∧ _
  have hN := square_mem_nhds ht₀
  let swap := (ContinuousLinearEquiv.prodComm ℝ ℝ ℝ).toContinuousLinearMap
  have hL : HasFDerivAt v L base := hDiff.hasFDerivAt
  have hswap : HasFDerivAt (v ∘ swap) (L.comp swap) base :=
    hL.comp base swap.hasFDerivAt
  have heq : v =ᶠ[nhds base] v ∘ swap := by
    filter_upwards [hN] with z hz
    exact (hSymm z hz).symm
  have hLs : L.comp swap = L := (hswap.congr_of_eventuallyEq heq).unique hL
  have hpartial : L (0, 1) = q :=
    (congrArg (fun f : (ℝ × ℝ) →L[ℝ] ℝ => f (1, 0)) hLs)
  have hdiag : L (1, 1) = 2 * q := by
    rw [show ((1, 1) : ℝ × ℝ) = (1, 0) + (0, 1) by ext <;> norm_num,
      map_add, hpartial]
    change q + q = 2 * q
    ring
  have hd : HasDerivAt (fun t : ℝ => v (t, t)) (2 * q) t₀ := by
    rw [← hdiag]
    have hg : HasDerivAt (fun t : ℝ => (t, t)) (1, 1) t₀ :=
      (hasDerivAt_id t₀).prodMk (hasDerivAt_id t₀)
    exact hL.comp_hasDerivAt (f := fun t : ℝ => (t, t)) t₀ hg
  refine ⟨hpartial, hdiag, hd, ?_, ?_⟩
  · intro y hy
    let g : ℝ →ᵃ[ℝ] (ℝ × ℝ) := AffineMap.lineMap base y
    have hbase : base ∈ unitClosedSquare := ⟨⟨ht₀.1.le, ht₀.2.le⟩, ⟨ht₀.1.le, ht₀.2.le⟩⟩
    have hg : ConvexOn ℝ (Set.Icc (0 : ℝ) 1) (v ∘ g) :=
      (hConv.comp_affineMap g).subset (by
        intro r hr
        exact hConv.1.segment_subset hbase hy (by rw [segment_eq_image_lineMap]; exact ⟨r, hr, rfl⟩))
        (convex_Icc _ _)
    have hgfun : (g : ℝ → ℝ × ℝ) = fun r => r • (y - base) + base :=
      funext (AffineMap.lineMap_apply_module' base y)
    have hgd : HasDerivAt g (y - base) 0 := by
      rw [hgfun]
      simpa only [id_eq, one_smul] using
        (((hasDerivAt_id (0 : ℝ)).smul_const (y - base)).add_const base)
    have hg0 : g 0 = base := AffineMap.lineMap_apply_zero _ _
    have hL0 : HasFDerivAt v L (g 0) := hg0.symm ▸ hL
    have hl := hL0.comp_hasDerivAt (0 : ℝ) hgd
    have hs := hg.le_slope_of_hasDerivWithinAt (x := 0) (y := 1)
      (by simp) (by simp) zero_lt_one hl.hasDerivWithinAt
    have hlin : L (y - base) = q * (y.1 - t₀) + q * (y.2 - t₀) := by
      rw [show y - base = (y.1 - t₀) • ((1, 0) : ℝ × ℝ) +
          (y.2 - t₀) • ((0, 1) : ℝ × ℝ) by
            ext <;> simp [base]]
      rw [map_add, map_smul, map_smul, hpartial]
      change (y.1 - t₀) * q + (y.2 - t₀) * q = _
      ring
    simp only [slope, Function.comp_apply, g, AffineMap.lineMap_apply_zero,
      AffineMap.lineMap_apply_one, sub_zero, inv_one, one_smul, hlin, vsub_eq_sub] at hs
    change v base + q * (y.1 - t₀) + q * (y.2 - t₀) ≤ v y
    linarith
  · intro c p hs hc
    let P := p.1 • ContinuousLinearMap.fst ℝ ℝ ℝ + p.2 • ContinuousLinearMap.snd ℝ ℝ ℝ
    have hlmin : IsLocalMin (fun y => v y - (c + P y)) base := by
      filter_upwards [hN] with y hy
      have h₁ := hs y hy
      have h₂ := hc.2
      change v base - (c + P base) ≤ v y - (c + P y)
      simp [P] at *
      linarith
    have hzero := hlmin.hasFDerivAt_eq_zero (hL.sub (P.hasFDerivAt.const_add c))
    have hLP : L = P := sub_eq_zero.mp hzero
    apply Prod.ext
    · change p.1 = q
      have h := congrArg (fun f : (ℝ × ℝ) →L[ℝ] ℝ => f (1, 0)) hLP
      simpa [P, q] using h.symm
    · change p.2 = q
      have h := congrArg (fun f : (ℝ × ℝ) →L[ℝ] ℝ => f (0, 1)) hLP
      simpa [P, hpartial] using h.symm

/-- Ch. 2 §2.3 corner-triangle exclusion: combines `hCornerVariationalSplit` with
`corner_triangle_quadratic_exclusion` to rule out NW, SE, and NE cutoff chords. -/
theorem corner_triangle_exclusion_of_split
    (M : Ch2MRZCoreModel) {a : ℝ} (ha : 0 < a) {c b₁ b₂ : ℝ × ℝ}
    (hc : IsCornerCutoffChord (M.v a) c b₁ b₂) :
    False := by
  obtain ⟨L, D, hL, hv, _, he, hr⟩ := M.hCornerVariationalSplit a ha c b₁ b₂ hc
  obtain ⟨k, hk⟩ := hr (by linarith)
  obtain ⟨_, _, hne, _, ⟨c₀, p, _, hcontact⟩, _⟩ := hc
  have hm : (1 / 2 : ℝ) • b₁ + (1 / 2 : ℝ) • b₂ ∈ segment ℝ b₁ b₂ :=
    ⟨1 / 2, 1 / 2, by norm_num, by norm_num, by norm_num, rfl⟩
  have h₁ := left_mem_segment ℝ b₁ b₂
  have h₂ := right_mem_segment ℝ b₁ b₂
  apply (corner_triangle_quadratic_exclusion a c hne (hk _ h₁) (hk _ h₂) (hk _ hm)).2
  rw [← hcontact] at h₁ h₂ hm
  rw [hm.2, h₁.2, h₂.2]
  simp only [Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
  ring

/-- Ch. 2 §2.3 full planar chord classification: every given paid two-ended supporting chord `(c₀, p)`
on the square must have symmetric positive slope `p = (q, q)` (`0 < q`), positive value `0 < c₀ + q * S`,
and contact set `affineContactSet (M.v a) c₀ p = swChord S` for some `S ∈ (0, 1)`
(eliminating `hClassify` as an assumption). -/
theorem paidTwoEndedChord_classified_as_swChord
    (M : Ch2MRZCoreModel) {a c₀ : ℝ} {p : ℝ × ℝ} (ha : 0 < a)
    (hchord : IsPaidTwoEndedChordAt (M.v a) c₀ p) :
    ∃ S ∈ Set.Ioo (0 : ℝ) 1, ∃ q : ℝ,
      0 < q ∧ p = (q, q) ∧ 0 < c₀ + q * S ∧
      affineContactSet (M.v a) c₀ p = swChord S ∧
      HasPaidSWChordAt (M.v a) S := by
  obtain ⟨hp, hs, hpaid, ⟨x, d, hd, hline⟩, ⟨w, hw⟩, b, hb, e, he, hbe⟩ := hchord
  obtain ⟨hseg, hfull⟩ :=
    paid_chord_contact_eq_segment_and_line_inter (M.hConv a ha) hs hd hline hw hb he hbe
  let C := affineContactSet (M.v a) c₀ p
  change C = segment ℝ b e at hseg
  have hcv : Convex ℝ C := hseg ▸ convex_segment b e
  obtain ⟨δ, hδ, hz⟩ := M.hZeroDiagNbhd a ha
  have horigin : (0, 0) ∉ C := fun h => (hpaid _ h).ne' (hz 0 ⟨le_rfl, hδ.1.le⟩)
  have exclude {c u v : ℝ × ℝ}
      (hu : u ∈ C ∩ unitBoundary) (hv : v ∈ C ∩ unitBoundary) (hne : u ≠ v)
      (hg : (c = (0, 1) ∧ ∃ α β : ℝ, β ∈ Set.Ioo 0 1 ∧ α ∈ Set.Ioc 0 1 ∧
          u = (0, β) ∧ v = (α, 1)) ∨
        (c = (1, 0) ∧ ∃ α β : ℝ, β ∈ Set.Ioo 0 1 ∧ α ∈ Set.Ioc 0 1 ∧
          u = (β, 0) ∧ v = (1, α)) ∨
        (c = (1, 1) ∧ ∃ α β : ℝ, α ∈ Set.Ico 0 1 ∧ β ∈ Set.Ico 0 1 ∧
          u = (α, 1) ∧ v = (1, β))) : False := by
    have h := (paid_chord_contact_eq_segment_and_line_inter
      (M.hConv a ha) hs hd hline hw hu hv hne).1
    exact corner_triangle_exclusion_of_split M ha
      ⟨hu.2, hv.2, hne, h ▸ hpaid, ⟨c₀, p, hs, h⟩, hg⟩
  have hwSeg : w ∈ segment ℝ b e := hseg ▸ hw.1
  have noSame (f : (ℝ × ℝ) → ℝ)
      (hf : ∀ (u v : ℝ × ℝ) (s t : ℝ), f (s • u + t • v) = s * f u + t * f v)
      {k : ℝ} (h₁ : f b = k) (h₂ : f e = k) : f w = k := by
    obtain ⟨s, t, _, _, hst, rfl⟩ := hwSeg
    rw [hf, h₁, h₂, ← add_mul, hst, one_mul]
  have noX {k : ℝ} (h₁ : b.1 = k) (h₂ : e.1 = k) : w.1 = k :=
    noSame Prod.fst (by intros; rfl) h₁ h₂
  have noY {k : ℝ} (h₁ : b.2 = k) (h₂ : e.2 = k) : w.2 = k :=
    noSame Prod.snd (by intros; rfl) h₁ h₂
  have cross (z : ℝ × ℝ) (hz' : z ∈ C)
      (hopp : (w.1-w.2 < 0 ∧ 0 < z.1-z.2) ∨ (0 < w.1-w.2 ∧ z.1-z.2 < 0)) :
      ∃ t ∈ Set.Ioo (0 : ℝ) 1, (t,t) ∈ C := by
    let r := (w.1-w.2) / ((w.1-w.2) - (z.1-z.2))
    have hr : 0 < r ∧ r < 1 := by
      rcases hopp with ⟨h₁,h₂⟩ | ⟨h₁,h₂⟩
      · have hd' : (w.1-w.2) - (z.1-z.2) < 0 := by linarith
        exact ⟨div_pos_of_neg_of_neg h₁ hd', (div_lt_iff_of_neg hd').mpr (by linarith)⟩
      · have hd' : 0 < (w.1-w.2) - (z.1-z.2) := by linarith
        exact ⟨div_pos h₁ hd', (div_lt_iff₀ hd').mpr (by linarith)⟩
    let m : ℝ × ℝ := (1-r) • w + r • z
    have hm : m ∈ C := hcv hw.1 hz' (by linarith [hr.2]) hr.1.le (by ring)
    have heq : m.1 = m.2 := by
      have hd' : (w.1-w.2) - (z.1-z.2) ≠ 0 := by rcases hopp with ⟨_,_⟩ | ⟨_,_⟩ <;> linarith
      dsimp [m, r]
      field_simp
      ring
    have hmon : 0 < m.1 ∧ m.1 < 1 := by
      have hw' := hw.2.1
      have hz'' := hz'.1.1
      have hs' : 0 < 1-r := sub_pos.mpr hr.2
      have hlo := mul_pos hs' hw'.1
      have hhi := mul_pos hs' (sub_pos.mpr hw'.2)
      have hzl := mul_nonneg hr.1.le hz''.1
      have hzu := mul_nonneg hr.1.le (sub_nonneg.mpr hz''.2)
      change 0 < (1-r)*w.1+r*z.1 ∧ (1-r)*w.1+r*z.1 < 1
      constructor <;> linarith
    exact ⟨m.1, hmon, (Prod.ext rfl heq : (m.1,m.1) = m) ▸ hm⟩
  -- If there is no interior diagonal contact, the interior point determines
  -- the side of the diagonal containing the entire chord.
  have hdiag : ∃ t ∈ Set.Ioo (0 : ℝ) 1, (t,t) ∈ C := by
    by_contra! hn
    have hne : w.1 ≠ w.2 := fun h =>
      hn w.1 hw.2.1 ((Prod.ext rfl h.symm : w = (w.1,w.1)) ▸ hw.1)
    have edge (z : ℝ × ℝ) (hz' : z ∈ unitBoundary) :
        z.1 = 0 ∨ z.2 = 0 ∨ z.1 = 1 ∨ z.2 = 1 := by
      by_contra! h
      exact hz'.2 ⟨⟨lt_of_le_of_ne hz'.1.1.1 h.1.symm, lt_of_le_of_ne hz'.1.1.2 h.2.2.1⟩,
        ⟨lt_of_le_of_ne hz'.1.2.1 h.2.1.symm, lt_of_le_of_ne hz'.1.2.2 h.2.2.2⟩⟩
    have above (z : ℝ × ℝ) (hz' : z ∈ C ∩ unitBoundary) (hle : z.1 ≤ z.2) :
        z.1 = 0 ∨ z.2 = 1 := by
      rcases edge z hz'.2 with h | h | h | h
      · exact Or.inl h
      · exact Or.inl (by linarith [hz'.2.1.1.1])
      · exact Or.inr (by linarith [hz'.2.1.2.2])
      · exact Or.inr h
    have below (z : ℝ × ℝ) (hz' : z ∈ C ∩ unitBoundary) (hle : z.2 ≤ z.1) :
        z.2 = 0 ∨ z.1 = 1 := by
      rcases edge z hz'.2 with h | h | h | h
      · exact Or.inl (by linarith [hz'.2.1.2.1])
      · exact Or.inl h
      · exact Or.inr h
      · exact Or.inr (by linarith [hz'.2.1.1.2])
    have nw {u v : ℝ × ℝ} (hu : u ∈ C ∩ unitBoundary) (hv : v ∈ C ∩ unitBoundary)
        (hne' : u ≠ v) (hx : u.1 = 0) (hy : v.2 = 1)
        (hx' : v.1 ≠ 0) (hy' : u.2 ≠ 1) : False := by
      have hp' : u.2 ≠ 0 := fun he => horigin ((Prod.ext hx he : u = (0, 0)) ▸ hu.1)
      exact exclude hu hv hne' (Or.inl ⟨rfl, v.1, u.2,
        ⟨lt_of_le_of_ne hu.2.1.2.1 hp'.symm, lt_of_le_of_ne hu.2.1.2.2 hy'⟩,
        ⟨lt_of_le_of_ne hv.2.1.1.1 hx'.symm, hv.2.1.1.2⟩,
        Prod.ext hx rfl, Prod.ext rfl hy⟩)
    have se {u v : ℝ × ℝ} (hu : u ∈ C ∩ unitBoundary) (hv : v ∈ C ∩ unitBoundary)
        (hne' : u ≠ v) (hx : u.2 = 0) (hy : v.1 = 1)
        (hx' : v.2 ≠ 0) (hy' : u.1 ≠ 1) : False := by
      have hp' : u.1 ≠ 0 := fun he => horigin ((Prod.ext he hx : u = (0, 0)) ▸ hu.1)
      exact exclude hu hv hne' (Or.inr (Or.inl ⟨rfl, v.2, u.1,
        ⟨lt_of_le_of_ne hu.2.1.1.1 hp'.symm, lt_of_le_of_ne hu.2.1.1.2 hy'⟩,
        ⟨lt_of_le_of_ne hv.2.1.2.1 hx'.symm, hv.2.1.2.2⟩,
        Prod.ext rfl hx, Prod.ext hy rfl⟩))
    rcases lt_or_gt_of_ne hne with hneg | hpos
    · have hle (z : ℝ × ℝ) (hz : z ∈ C) : z.1 ≤ z.2 := by
        by_contra! hh
        obtain ⟨t, ht, hc⟩ := cross z hz (Or.inl ⟨sub_neg.mpr hneg, sub_pos.mpr hh⟩)
        exact hn t ht hc
      rcases above b hb (hle b hb.1) with h₁|h₁ <;> rcases above e he (hle e he.1) with h₂|h₂
      · exact hw.2.1.1.ne' (noX h₁ h₂)
      · exact nw hb he hbe h₁ h₂ (fun h => hw.2.1.1.ne' (noX h₁ h))
          (fun h => hw.2.2.2.ne (noY h h₂))
      · exact nw he hb hbe.symm h₂ h₁ (fun h => hw.2.1.1.ne' (noX h h₂))
          (fun h => hw.2.2.2.ne (noY h₁ h))
      · exact hw.2.2.2.ne (noY h₁ h₂)
    · have hle (z : ℝ × ℝ) (hz : z ∈ C) : z.2 ≤ z.1 := by
        by_contra! hh
        obtain ⟨t, ht, hc⟩ := cross z hz (Or.inr ⟨sub_pos.mpr hpos, sub_neg.mpr hh⟩)
        exact hn t ht hc
      rcases below b hb (hle b hb.1) with h₁|h₁ <;> rcases below e he (hle e he.1) with h₂|h₂
      · exact hw.2.2.1.ne' (noY h₁ h₂)
      · exact se hb he hbe h₁ h₂ (fun h => hw.2.2.1.ne' (noY h₁ h))
          (fun h => hw.2.1.2.ne (noX h h₂))
      · exact se he hb hbe.symm h₂ h₁ (fun h => hw.2.2.1.ne' (noY h h₂))
          (fun h => hw.2.1.2.ne (noX h₁ h))
      · exact hw.2.1.2.ne (noX h₁ h₂)
  obtain ⟨t, ht, htC⟩ := hdiag
  let q := fderiv ℝ (M.v a) (t,t) (1,0)
  have hsym := symmetric_diag_fderiv_and_supporting_slope
    (M.hConv a ha) (M.hSymm a ha) ht (M.hDiagDiff a ha t ht)
  have hpq : p = (q,q) := hsym.2.2.2.2 _ _ hs htC
  have hq : 0 < q := by
    have hq0 : q ≠ 0 := fun h => hp (by simp [hpq, h])
    have hbase : (t,t) ∈ unitClosedSquare := htC.1
    have hc : (0,0) ∈ unitClosedSquare := ⟨⟨le_rfl, zero_le_one⟩, ⟨le_rfl, zero_le_one⟩⟩
    have hm := M.hMono a ha (0,0) (t,t) hc hbase ht.1.le ht.1.le
    have hh := hsym.2.2.2.1 _ hc
    change M.v a (t,t) + q * (0-t) + q * (0-t) ≤ M.v a (0,0) at hh
    by_contra! h
    have := mul_neg_of_neg_of_pos (lt_of_le_of_ne h hq0) ht.1
    nlinarith
  have hswap (y : ℝ × ℝ) (hy : y ∈ C) : (y.2,y.1) ∈ C := by
    refine ⟨⟨hy.1.2, hy.1.1⟩, ?_⟩
    rw [hpq]
    have hh := hy.2
    rw [hpq] at hh
    rw [M.hSymm a ha y hy.1, hh]
    dsimp
    ring
  have hoff : ∃ y ∈ C, y.1 ≠ y.2 := by
    by_contra! hn
    have corner (y : ℝ × ℝ) (hy : y ∈ C ∩ unitBoundary) : y = (1,1) := by
      have h := hn y hy.1
      have hpos : 0 < y.1 := by
        by_contra! hn'
        have hy0 : y = (0, 0) := by
          apply Prod.ext
          · exact le_antisymm hn' hy.2.1.1.1
          · change y.2 = 0
            rw [← h]
            exact le_antisymm hn' hy.2.1.1.1
        exact horigin (hy0 ▸ hy.1)
      have ht' : y.1 = 1 := by
        by_contra hn'
        have hlt := lt_of_le_of_ne hy.2.1.1.2 hn'
        exact hy.2.2 ⟨⟨hpos,hlt⟩,⟨by linarith,by linarith⟩⟩
      exact Prod.ext ht' (by linarith)
    exact hbe ((corner b hb).trans (corner e he).symm)
  obtain ⟨y, hy, hyne⟩ := hoff
  obtain ⟨u, hu⟩ := hline _ hy
  obtain ⟨v, hv⟩ := hline _ (hswap y hy)
  have hdelta : (u-v)*d.1 = y.1-y.2 := by
    have h₁ := congrArg Prod.fst hu
    have h₂ := congrArg Prod.fst hv
    change y.1 = x.1 + u*d.1 at h₁
    change y.2 = x.1 + v*d.1 at h₂
    linarith [show (u-v)*d.1 = u*d.1-v*d.1 by ring]
  have hdu : u-v ≠ 0 := by
    intro h
    simp [h] at hdelta
    exact hyne (sub_eq_zero.mp hdelta.symm)
  have hd₁ : d.1 ≠ 0 := by
    intro h
    simp [h] at hdelta
    exact hyne (sub_eq_zero.mp hdelta.symm)
  -- The two reflected contacts have the same coordinate sum, so the line
  -- through them has constant coordinate sum.
  have hdSum : d.1 + d.2 = 0 := by
    have h₁ : y.1+y.2 = x.1+x.2 + u*(d.1+d.2) := by
      conv_lhs => rw [hu]
      dsimp
      ring
    have h₂ : y.2+y.1 = x.1+x.2 + v*(d.1+d.2) := by
      conv_lhs => rw [← show ((y.2,y.1) : ℝ × ℝ).1 = y.2 from rfl,
        ← show ((y.2,y.1) : ℝ × ℝ).2 = y.1 from rfl, hv]
      dsimp
      ring
    exact (mul_eq_zero.mp (show (u-v)*(d.1+d.2) = 0 by linarith
      [show (u-v)*(d.1+d.2) = u*(d.1+d.2)-v*(d.1+d.2) by ring])).resolve_left hdu
  let S := x.1+x.2
  have hC : C = swChord S := by
    change affineContactSet (M.v a) c₀ p = swChord S
    rw [hfull]
    ext z
    change (z ∈ unitClosedSquare ∧ ∃ r : ℝ, z = x + r • d) ↔
      z ∈ unitClosedSquare ∧ z.1 + z.2 = S
    constructor
    · rintro ⟨hz,r,rfl⟩
      exact ⟨hz, by change x.1+r*d.1+(x.2+r*d.2) = x.1+x.2; linear_combination r * hdSum⟩
    · rintro ⟨hz, hz'⟩
      refine ⟨hz, (z.1-x.1)/d.1, ?_⟩
      have h₁ : z.1 = x.1+(z.1-x.1)/d.1*d.1 := by field_simp; ring
      have h₂ : z.2 = x.2+(z.1-x.1)/d.1*d.2 := by
        change z.1+z.2=x.1+x.2 at hz'
        linarith [h₁, show (z.1-x.1)/d.1*d.1+(z.1-x.1)/d.1*d.2 = 0 by
          rw [← mul_add, hdSum, mul_zero]]
      exact Prod.ext h₁ h₂
  have hSt : 2*t = S := by
    have h := (hC ▸ htC).2
    change t+t = S at h
    linarith
  have hS : S ∈ Set.Ioo (0 : ℝ) 1 := by
    refine ⟨by linarith [ht.1], ?_⟩
    by_contra! h
    have hS' : S-1 ∈ Set.Ico (0 : ℝ) 1 := ⟨by linarith, by linarith [ht.2]⟩
    have hU : (S-1,1) ∈ C ∩ unitBoundary := by
      have hsq : (S-1,1) ∈ unitClosedSquare := ⟨⟨hS'.1,hS'.2.le⟩,⟨zero_le_one,le_rfl⟩⟩
      exact ⟨hC.symm ▸ (show (S-1,1) ∈ swChord S from ⟨hsq, by dsimp [coordSum]; ring⟩),
        hsq, fun ho => lt_irrefl _ ho.2.2⟩
    have hV : (1,S-1) ∈ C ∩ unitBoundary := by
      exact ⟨hswap _ hU.1, ⟨hU.2.1.2,hU.2.1.1⟩, fun ho => lt_irrefl _ ho.1.2⟩
    exact exclude hU hV (fun he => hS'.2.ne (congrArg Prod.fst he))
      (Or.inr (Or.inr ⟨rfl, S-1, S-1, hS', hS', rfl, rfl⟩))
  have hvpos := hpaid _ htC
  have heq := htC.2
  rw [hpq] at heq
  have hpos : 0 < c₀ + q*S := by
    change M.v a (t,t) = c₀ + q*t + q*t at heq
    nlinarith [congrArg (fun x : ℝ => q*x) hSt]
  exact ⟨S, hS, q, hq, hpq, hpos, hC, hS, c₀, q, hq, hpos, hpq ▸ hs, hpq ▸ hC⟩

private theorem hinge_convex {E : Type*} [AddCommGroup E] [Module ℝ E]
    {s : Set E} {f : E → ℝ} {k : ℝ} (hf : ConvexOn ℝ s f) (hk : 0 ≤ k) :
    ConvexOn ℝ s (fun y => k * (max (f y) 0)^2) := by
  have hm : ConvexOn ℝ s (fun y => max (f y) 0) := hf.sup (convexOn_const 0 hf.1)
  have hp := hm.pow (fun y _ => le_max_right (f y) 0) 2
  exact hp.smul hk

private theorem hinge_deriv (k d x : ℝ) :
    HasDerivAt (fun t : ℝ => k * (max (t-d) 0)^2) (2*k*max (x-d) 0) x := by
  have hp (s : ℝ) : HasDerivAt (fun t : ℝ => k * (t-d)^2) (2*k*(s-d)) s := by
    convert (((hasDerivAt_id s).sub_const d).pow 2).const_mul k using 1 <;> simp [id_eq]; ring
  rcases lt_trichotomy x d with h | rfl | h
  · rw [max_eq_right (sub_nonpos.mpr h.le), mul_zero]
    apply (hasDerivAt_const x (0 : ℝ)).congr_of_eventuallyEq
    filter_upwards [Iio_mem_nhds h] with y hy
    simp [max_eq_right (sub_nonpos.mpr (show y < d from hy).le)]
  · rw [sub_self, max_self, mul_zero]
    have h₁ : HasDerivWithinAt (fun t : ℝ => k * (max (t-x) 0)^2) 0 (Set.Iic x) x := by
      apply (hasDerivAt_const x (0 : ℝ)).hasDerivWithinAt.congr
      · intro t ht
        simp [max_eq_right (sub_nonpos.mpr (show t ≤ x from ht))]
      · simp
    have h₂ : HasDerivWithinAt (fun t : ℝ => k * (max (t-x) 0)^2) 0 (Set.Ici x) x := by
      have h := hp x
      rw [sub_self, mul_zero] at h
      apply h.hasDerivWithinAt.congr
      · intro t ht
        simp [max_eq_left (sub_nonneg.mpr (show x ≤ t from ht))]
      · simp
    apply (h₁.union h₂).hasDerivAt
    rw [Set.Iic_union_Ici]
    exact Filter.univ_mem
  · rw [max_eq_left (sub_nonneg.mpr h.le)]
    apply (hp x).congr_of_eventuallyEq
    filter_upwards [Ioi_mem_nhds h] with y hy
    simp [max_eq_left (sub_nonneg.mpr (show d < y from hy).le)]

private theorem hinge_linear_deriv {d x : ℝ} (hx : d < x) (k : ℝ) :
    HasDerivAt (fun t : ℝ => k * max (t-d) 0) k x := by
  have h : HasDerivAt (fun t : ℝ => k * (t-d)) k x := by
    simpa using ((hasDerivAt_id x).sub_const d).const_mul k
  apply h.congr_of_eventuallyEq
  filter_upwards [Ioi_mem_nhds hx] with y hy
  simp [max_eq_left (sub_nonneg.mpr (show d < y from hy).le)]

/-- Ch. 2 §2.6 analytic properties of the lower barrier `smallBarrierH a`: convexity, continuity,
nonpositivity on the west edge, derivatives, boundary residual fluxes, and `H(exclCutoff a, 0) = lowerBarrierB a`. -/
theorem smallBarrierH_convex_deriv_and_flux
    {a : ℝ} (ha0 : 0 ≤ a) (ha2 : a ≤ 2) :
    ConvexOn ℝ unitClosedSquare (smallBarrierH a) ∧
    ContinuousOn (smallBarrierH a) unitClosedSquare ∧
    (∀ y₂ ∈ Set.Icc (0 : ℝ) 1, smallBarrierH a (0, y₂) ≤ 0) ∧
    (∀ x : ℝ, HasDerivAt (fun t : ℝ => (3 / 2) * (max (t - (2 - a) / 3) 0) ^ 2)
      (3 * max (x - (2 - a) / 3) 0) x) ∧
    (∀ x : ℝ, (2 - a) / 3 < x →
      HasDerivAt (fun t : ℝ => 3 * max (t - (2 - a) / 3) 0) 3 x) ∧
    (∀ x y₂ : ℝ, HasDerivAt (fun t : ℝ => smallBarrierH a (x, t)) a y₂) ∧
    (3 * max (1 - (2 - a) / 3) 0 - (a + 1) = 0) ∧
    (-(a - (a + (0 : ℝ))) = 0) ∧
    (a - (a + 1) = -1) ∧
    smallBarrierH a (exclCutoff a, 0) = lowerBarrierB a := by
  have hs := convex_unit_square
  have hc₁ : ConvexOn ℝ unitClosedSquare (fun y : ℝ × ℝ => y.1 - (2 - a) / 3) :=
    ((LinearMap.fst ℝ ℝ ℝ).convexOn hs).add (convexOn_const _ hs)
      |>.congr (fun _ _ => sub_eq_add_neg _ _ |>.symm)
  have hc₂ : ConvexOn ℝ unitClosedSquare (fun y : ℝ × ℝ => a * (y.2 - 1)) := by
    let L := a • LinearMap.snd ℝ ℝ ℝ
    apply ((L.convexOn hs).add (convexOn_const (-a) hs)).congr
    intro y _
    change a * y.2 + -a = a * (y.2 - 1)
    ring
  refine ⟨(hinge_convex hc₁ (by norm_num : (0 : ℝ) ≤ 3/2)).add hc₂, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · unfold smallBarrierH
    fun_prop
  · intro y hy
    have hd : 0 ≤ (2 - a) / 3 := by linarith
    simp only [smallBarrierH, zero_sub, max_eq_right (neg_nonpos.mpr hd), zero_pow (by decide : 2 ≠ 0), mul_zero, zero_add]
    exact mul_nonpos_of_nonneg_of_nonpos ha0 (sub_nonpos.mpr hy.2)
  · intro x
    convert hinge_deriv (3/2) ((2-a)/3) x using 1; ring
  · intro x hx
    exact hinge_linear_deriv hx 3
  · intro x y
    simpa only [smallBarrierH, id_eq, mul_one] using
      (((hasDerivAt_id y).sub_const 1).const_mul a).const_add
        ((3/2) * (max (x - (2-a)/3) 0)^2)
  · rw [max_eq_left (by linarith : 0 ≤ 1 - (2-a)/3)]
    ring
  · ring
  · ring
  · simp [smallBarrierH, lowerBarrierB]
    ring

/-- Ch. 2 §2.6 small-parameter barrier comparison: proves `smallBarrierH a ≤ M.v a` on `[0, 1]^2`
and `HasPaidTwoEndedChord (M.v a) → lowerBarrierB a ≤ 0` for `0 < a < 2`
(eliminating `hSmallBarrier` as an assumption). -/
theorem small_parameter_lower_barrier_of_chord
    (M : Ch2MRZCoreModel) {a : ℝ} (ha0 : 0 < a) (ha2 : a < 2) :
    (∀ y ∈ unitClosedSquare, smallBarrierH a y ≤ M.v a y) ∧
    (HasPaidTwoEndedChord (M.v a) → lowerBarrierB a ≤ 0) := by
  obtain ⟨hcv, hct, _, _, _, _, _, _, _, hB⟩ :=
    smallBarrierH_convex_deriv_and_flux ha0.le ha2.le
  have hmin := M.hMinimizer a ha0 (fun y => max (M.v a y) (smallBarrierH a y))
    ((M.hConv a ha0).sup hcv) (by intro y hy; exact ((M.hCont a ha0) y hy).max (hct y hy))
    (fun y hy => (M.hNonneg a ha0 y hy).trans (le_max_left _ _))
  obtain ⟨D, hD, he, hr⟩ := M.hSmallBarrierVariational a ha0 ha2
  have hi : 0 ≤ ∫ x in (0 : ℝ)..1, max (smallBarrierH a (x, 1) - M.v a (x, 1)) 0 :=
    intervalIntegral.integral_nonneg zero_le_one (fun _ _ => le_max_right _ _)
  have hcomp : ∀ y ∈ unitClosedSquare, smallBarrierH a y ≤ M.v a y := by
    intro y hy
    have hzero := hr (by linarith) y hy
    have hle := le_max_left (smallBarrierH a y - M.v a y) 0
    linarith
  refine ⟨hcomp, ?_⟩
  rintro ⟨c, p, hch⟩
  obtain ⟨S, _, q, hq, rfl, _, hcontact, hc⟩ :=
    paidTwoEndedChord_classified_as_swChord M ha0 hch
  obtain ⟨hbal, hqa⟩ := M.hCutMassBalance a S ha0 hc c q hq hch.2.1 hcontact
  obtain ⟨_, _, hκ, hS⟩ :=
    slope_formula_and_cutoff_bounds_of_cutBalance (h := c) hc.1.1 hq hbal hqa
  obtain ⟨ht, _, _, hkt⟩ := exclCutoff_spec_and_kappa_inv ha0.le
  have hcut : exclCutoff a < S := by
    by_contra! hn
    have hpos : 0 < S := hc.1.1
    have hi := one_div_le_one_div_of_le (show 0 < 2*S by positivity)
      (show 2*S ≤ 2*exclCutoff a by linarith)
    unfold kappa at hκ hkt
    linarith [hκ, hkt]
  obtain ⟨J, L, D, hD, hD', hJ, hJ', hL, hL', hself, hconst⟩ :=
    M.hInnerVariationalSplit a S ha0 hc hS hcut
  obtain ⟨hvar, hzero⟩ := innerFirstVariation_nonneg_and_zero_on_profile ha0.le hcut.le hS
  have hv := hvar (M.hConv a ha0) (M.hCont a ha0) (M.hNonneg a ha0)
  rw [hL, hL, hzero] at hJ
  rw [hself] at hJ'
  obtain ⟨k, hk, hkJ⟩ := hconst (by linarith)
  have hk0 : k = 0 := by linarith
  have hy : (exclCutoff a, 0) ∈ unitClosedSquare :=
    ⟨⟨ht.le, lt_trans hcut hc.1.2 |>.le⟩, ⟨le_refl _, zero_le_one⟩⟩
  have hyT : (exclCutoff a, 0) ∈ swTriangle S := ⟨hy, by simpa [coordSum] using hcut.le⟩
  have heq := hk _ hyT
  simp [coordSum, innerProfile, hk0] at heq
  rw [← hB]
  exact (hcomp _ hy).trans_eq heq

/-- Ch. 2 §2.6 analytic properties of the NE corner perturbation `nePerturb h p ε`: convexity,
continuity, derivatives, positive lift `(3/4) * ε^2` at `(1, 1)`, and strict negative boundary flux weight. -/
theorem nePerturb_convex_deriv_and_flux
    {a h p ε : ℝ} (hε0 : 0 < ε) (hε1 : ε ≤ 1) (hp : p + (3 / 2) * ε < a + 1) :
    ConvexOn ℝ unitClosedSquare (nePerturb h p ε) ∧
    ContinuousOn (nePerturb h p ε) unitClosedSquare ∧
    (∀ s : ℝ, HasDerivAt (fun t : ℝ => (3 / 4) * (max (t - (2 - ε)) 0) ^ 2)
      ((3 / 2) * max (s - (2 - ε)) 0) s) ∧
    (∀ s : ℝ, 2 - ε < s →
      HasDerivAt (fun t : ℝ => (3 / 2) * max (t - (2 - ε)) 0) (3 / 2) s) ∧
    nePerturb h p ε (1, 1) - (h + 2 * p) = (3 / 4) * ε ^ 2 ∧
    0 < nePerturb h p ε (1, 1) - (h + 2 * p) ∧
    (∀ t ∈ Set.Icc (1 - ε) 1, p + (3 / 2) * (t + ε - 1) - (a + 1) < 0) := by
  have _ := hε1
  have hs := convex_unit_square
  let L := LinearMap.fst ℝ ℝ ℝ + LinearMap.snd ℝ ℝ ℝ
  have hg : ConvexOn ℝ unitClosedSquare (fun y : ℝ × ℝ => y.1 + y.2 - (2 - ε)) :=
    ((L.convexOn hs).add (convexOn_const (-(2-ε)) hs)).congr
      (fun _ _ => (sub_eq_add_neg _ _).symm)
  have haff : ConvexOn ℝ unitClosedSquare (fun y : ℝ × ℝ => h + p * (y.1 + y.2)) :=
    (convexOn_const h hs).add ((p • L).convexOn hs)
  have hlift : nePerturb h p ε (1, 1) - (h + 2*p) = (3/4)*ε^2 := by
    unfold nePerturb
    dsimp
    rw [show 1 + 1 - (2 - ε) = ε by ring, max_eq_left hε0.le]
    ring
  refine ⟨haff.add (hinge_convex hg (by norm_num : (0 : ℝ) ≤ 3/4)), ?_, ?_, ?_,
    hlift, ?_, ?_⟩
  · unfold nePerturb
    fun_prop
  · intro s
    convert hinge_deriv (3/4) (2-ε) s using 1; ring
  · intro s hs'
    exact hinge_linear_deriv hs' (3/2)
  · rw [hlift]
    positivity
  · intro t ht
    linarith [ht.2]

/-- Ch. 2 §2.6 NE corner slope lower bound: any supporting affine plane `(p, p)` touching
`M.v a` at `(1, 1)` satisfies `a + 1 ≤ p`. -/
theorem ne_corner_slope_ge_a_add_one
    (M : Ch2MRZCoreModel) {a h p : ℝ} (ha : 0 < a)
    (hsupp : IsSupportingAffine (M.v a) h (p, p))
    (hcorner : M.v a (1, 1) = h + 2 * p) :
    a + 1 ≤ p := by
  by_contra! hn
  let ε := min 1 ((a + 1 - p) / 3)
  have hε0 : 0 < ε := lt_min zero_lt_one (by linarith)
  have hε1 : ε ≤ 1 := min_le_left _ _
  have hp : p + (3 / 2) * ε < a + 1 := by
    have hle : ε ≤ (a + 1 - p) / 3 := min_le_right _ _
    linarith
  obtain ⟨hcv, hct, _, _, _, hlift, hflux⟩ :=
    nePerturb_convex_deriv_and_flux hε0 hε1 hp
  have hmin := M.hMinimizer a ha (fun y => max (M.v a y) (nePerturb h p ε y))
    ((M.hConv a ha).sup hcv) (by intro y hy; exact ((M.hCont a ha) y hy).max (hct y hy))
    (fun y hy => (M.hNonneg a ha y hy).trans (le_max_left _ _))
  obtain ⟨D, hD, he, hr⟩ := M.hNEVariationalSplit a h p ε ha hsupp hcorner hε0 hε1
  have hi (f : ℝ → ℝ × ℝ) :
      (∫ t in (1-ε)..1, (p + (3/2)*(t+ε-1) - (a+1)) *
        max (nePerturb h p ε (f t) - M.v a (f t)) 0) ≤ 0 :=
    by
      apply neg_nonneg.mp
      rw [← intervalIntegral.integral_neg]
      exact intervalIntegral.integral_nonneg (by linarith) (fun t ht =>
        neg_nonneg.mpr (mul_nonpos_of_nonpos_of_nonneg (hflux t ht).le (le_max_right _ _)))
  have hz := hr (by linarith [hi (fun t => (1,t)), hi (fun t => (t,1))])
    (1, 1) (by exact ⟨⟨zero_le_one, le_rfl⟩, ⟨zero_le_one, le_rfl⟩⟩)
  have hle := le_max_left (nePerturb h p ε (1,1) - M.v a (1,1)) 0
  linarith

/-- Ch. 2 §2.6 large-parameter chord existence: for all `2 ≤ a`, `HasPaidTwoEndedChord (M.v a)` holds
(eliminating `hLargeParam` as an assumption). -/
theorem large_parameter_has_paid_chord
    (M : Ch2MRZCoreModel) {a : ℝ} (ha : 2 ≤ a) :
    HasPaidTwoEndedChord (M.v a) := by
  by_contra hno
  have ha0 : 0 < a := by linarith
  let q (t : ℝ) := fderiv ℝ (M.v a) (t,t) (1,0)
  have hd (t : ℝ) (ht : t ∈ Set.Ioo (0 : ℝ) 1) :=
    symmetric_diag_fderiv_and_supporting_slope
      (M.hConv a ha0) (M.hSymm a ha0) ht (M.hDiagDiff a ha0 t ht)
  have hd' (t : ℝ) (ht : t ∈ Set.Ioo (0 : ℝ) 1) :
      HasDerivAt (fun s : ℝ => M.v a (s,s)) (2*q t) t := (hd t ht).2.2.1
  have hsup (t : ℝ) (ht : t ∈ Set.Ioo (0 : ℝ) 1) (y : ℝ × ℝ) (hy : y ∈ unitClosedSquare) :
      M.v a (t,t) + q t*(y.1-t) + q t*(y.2-t) ≤ M.v a y := (hd t ht).2.2.2.1 y hy
  have sq {t : ℝ} (ht : t ∈ Set.Ioo (0 : ℝ) 1) : (t,t) ∈ unitClosedSquare :=
    ⟨⟨ht.1.le,ht.2.le⟩,⟨ht.1.le,ht.2.le⟩⟩
  have hmono : MonotoneOn q (Set.Ioo 0 1) := by
    intro s hs t ht hst
    rcases hst.eq_or_lt with rfl | hst
    · exact le_rfl
    have h₁ := hsup s hs (t,t) (sq ht)
    have h₂ := hsup t ht (s,s) (sq hs)
    change M.v a (s,s) + q s*(t-s) + q s*(t-s) ≤ M.v a (t,t) at h₁
    change M.v a (t,t) + q t*(s-t) + q t*(s-t) ≤ M.v a (s,s) at h₂
    by_contra! h
    nlinarith [mul_pos (sub_pos.mpr h) (sub_pos.mpr hst)]
  obtain ⟨δ, hδ, hz⟩ := M.hZeroDiagNbhd a ha0
  let s := δ/2
  have hs : s ∈ Set.Ioo (0 : ℝ) 1 := ⟨by dsimp [s]; linarith [hδ.1],
    by dsimp [s]; linarith [hδ.2]⟩
  have hsδ : s < δ := by dsimp [s]; linarith [hδ.1]
  have hconst : HasDerivAt (fun t : ℝ => M.v a (t,t)) 0 s := by
    apply (hasDerivAt_const s (0 : ℝ)).congr_of_eventuallyEq
    filter_upwards [isOpen_Ioo.mem_nhds (show s ∈ Set.Ioo 0 δ from ⟨hs.1,hsδ⟩)] with t ht
    exact hz t ⟨ht.1.le,ht.2.le⟩
  have hq₀ : q s = 0 := by linarith [(hd' s hs).unique hconst]
  let t (n : ℕ) : ℝ := 1 - 1 / ((n : ℝ) + 2)
  have ht (n : ℕ) : t n ∈ Set.Ioo (0 : ℝ) 1 := by
    have hn : 0 ≤ (n : ℝ) := Nat.cast_nonneg n
    have hp : 0 < (n : ℝ)+2 := by linarith
    have hl : 1 / ((n : ℝ)+2) < 1 := (div_lt_iff₀ hp).mpr (by linarith)
    exact ⟨sub_pos.mpr hl, sub_lt_self _ (div_pos zero_lt_one hp)⟩
  have htmono : Monotone t := by
    intro m n hmn
    exact sub_le_sub_left (one_div_le_one_div_of_le (by positivity)
      (by gcongr)) _
  have hb (n : ℕ) : q (t n) ≤ 3*(1-s) := by
    by_cases h : s ≤ t n
    · have hb' := M.hDiagSecondDerivBound a ha0 hno s (t n) hs.1 h (ht n).2
      rw [(hd (t n) (ht n)).2.1, (hd s hs).2.1] at hb'
      change 2*q (t n) - 2*q s ≤ 6*(t n-s) at hb'
      linarith [(ht n).2]
    · have := hmono (ht n) hs (le_of_not_ge h)
      linarith [hs.2]
  let p := sSup (Set.range fun n => q (t n))
  have hbd : BddAbove (Set.range fun n => q (t n)) := ⟨_, Set.forall_mem_range.mpr hb⟩
  have hp : p ∈ Set.Icc 0 (3*(1-s)) := by
    refine ⟨?_, csSup_le (Set.range_nonempty _) (Set.forall_mem_range.mpr hb)⟩
    have hs₀ : s ≤ t 0 := by
      norm_num [s, t]
      linarith [hδ.2]
    calc
      0 = q s := hq₀.symm
      _ ≤ q (t 0) := hmono hs (ht 0) hs₀
      _ ≤ p := le_csSup hbd ⟨0, rfl⟩
  have hqp : Filter.Tendsto (fun n => q (t n)) Filter.atTop (nhds p) := by
    rw [show p = ⨆ n, q (t n) from sSup_range]
    exact tendsto_atTop_ciSup (fun m n hm => hmono (ht m) (ht n) (htmono hm)) hbd
  have htlim : Filter.Tendsto t Filter.atTop (nhds 1) := by
    have hlim : Filter.Tendsto (fun n : ℕ => 1 / ((n : ℝ)+2)) Filter.atTop (nhds 0) := by
      simpa [Function.comp_def, Nat.cast_add, add_assoc, one_add_one_eq_two] using
        ((tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).comp (Filter.tendsto_add_atTop_nat 1))
    simpa [t] using tendsto_const_nhds.sub hlim
  have hcorner : (1,1) ∈ unitClosedSquare :=
    ⟨⟨zero_le_one, le_rfl⟩,⟨zero_le_one, le_rfl⟩⟩
  have hvlim : Filter.Tendsto (fun n => M.v a (t n,t n)) Filter.atTop (nhds (M.v a (1,1))) :=
    ((M.hCont a ha0) (1,1) hcorner).tendsto.comp
      (tendsto_nhdsWithin_iff.mpr ⟨htlim.prodMk_nhds htlim,
        Filter.Eventually.of_forall (fun n => sq (ht n))⟩)
  let h := M.v a (1,1) - 2*p
  have hplane : IsSupportingAffine (M.v a) h (p,p) := by
    intro y hy
    have hlim : Filter.Tendsto
        (fun n => M.v a (t n,t n) + q (t n) * (y.1 - t n) + q (t n) * (y.2 - t n))
        Filter.atTop (nhds (M.v a (1,1) + p * (y.1 - 1) + p * (y.2 - 1))) :=
      (hvlim.add (hqp.mul (tendsto_const_nhds.sub htlim))).add
        (hqp.mul (tendsto_const_nhds.sub htlim))
    have he : M.v a (1,1) + p*(y.1-1) + p*(y.2-1) ≤ M.v a y :=
      le_of_tendsto' hlim (fun n => hsup (t n) (ht n) y hy)
    change h + p*y.1 + p*y.2 ≤ M.v a y
    dsimp [h]
    linarith
  have hlow := ne_corner_slope_ge_a_add_one M ha0 hplane (by dsimp [h]; ring)
  linarith [hs.1, hp.2]

/-- Main Ch. 2 Unique Critical Threshold Theorem derived directly from `Ch2MRZCoreModel`
(eliminating ALL 6 original F06 assumptions: `hSWChordSlope`, `hInnerEq`, `hContinue`,
`hClassify`, `hSmallBarrier`, and `hLargeParam`). -/
theorem unique_critical_threshold_of_mrz_core (M : Ch2MRZCoreModel) :
    let SStar := sSup (paidSWChordSums M.v)
    let aStar := kappa SStar
    0 < SStar ∧ SStar < Real.sqrt (2 / 3) ∧
    (2949 / 100000 : ℝ) < aStar ∧ aStar < 2 ∧
    paidChordParams M.v = Set.Ioi aStar ∧
    (∀ a' : ℝ, paidChordParams M.v = Set.Ioi a' → a' = aStar) ∧
    (∀ a ∈ Set.Ioc (0 : ℝ) aStar, ¬ HasPaidTwoEndedChord (M.v a)) ∧
    {y ∈ unitClosedSquare | M.v aStar y = 0} = swTriangle SStar := by
  let P : Ch2PrimitiveModel :=
    { v := M.v
      hNonneg := M.hNonneg
      hConv := M.hConv
      hCont := M.hCont
      hNoPaid2DFace := M.hNoPaid2DFace
      hClassify := fun a ha ⟨c, p, hc⟩ => by
        obtain ⟨S, _, q, _, _, _, _, hS⟩ := paidTwoEndedChord_classified_as_swChord M ha hc
        exact ⟨S, hS⟩
      hCutMassBalance := M.hCutMassBalance
      hInnerVariationalSplit := M.hInnerVariationalSplit
      J := M.J
      hMinimizerUnique := M.hMinimizerUnique
      hContinuationVariationalSplit := M.hContinuationVariationalSplit
      hLargeParam := fun _ => large_parameter_has_paid_chord M
      hSmallBarrier := fun _ ha ha₂ => (small_parameter_lower_barrier_of_chord M ha ha₂).2 }
  exact unique_critical_threshold_of_primitive P


end F06FormalEconLab.Ch2
