import F06FormalEconLab.Ch2.MRZCoreClosure
import Mathlib.Analysis.Normed.Affine.AddTorsorBases
import F06FormalEconLab.Bridges.Ch2ToCh64BridgeDefs

namespace F06FormalEconLab.Bridges
open MeasureTheory
open F06FormalEconLab.Ch6_4 F06FormalEconLab.Ch2

/-- Any convex subset of `ℝ × ℝ` with empty interior is collinear (`⊆ x₀ + ℝ • d`, `d ≠ 0`). -/
theorem collinear_of_convex_empty_interior
    {C : Set (ℝ × ℝ)}
    (hConv : Convex ℝ C)
    (hEmptyInt : interior C = ∅) :
    ∃ x₀ d : ℝ × ℝ, d ≠ (0, 0) ∧ ∀ y ∈ C, ∃ t : ℝ, y = x₀ + t • d := by
  classical
  have hunit : ((1, 0) : ℝ × ℝ) ≠ (0, 0) := by norm_num
  by_cases hC : C.Nonempty
  · obtain ⟨x, hx⟩ := hC
    let A := affineSpan ℝ C
    have hxA : x ∈ A := subset_affineSpan ℝ C hx
    have hdir : A.direction ≠ ⊤ := by
      intro h
      have htop : A = ⊤ := (AffineSubspace.direction_eq_top_iff_of_nonempty ⟨x, hxA⟩).mp h
      have hInt := hConv.interior_nonempty_iff_affineSpan_eq_top.mpr htop
      simp [hEmptyInt] at hInt
    have hdim : Module.finrank ℝ A.direction < 2 := by
      have hlt := Submodule.finrank_lt_finrank_of_lt
        (lt_top_iff_ne_top.mpr hdir)
      simpa [Module.finrank_prod] using hlt
    by_cases hzero : Module.finrank ℝ A.direction = 0
    · refine ⟨x, (1, 0), hunit, fun y hy => ⟨0, ?_⟩⟩
      have hd : y - x ∈ A.direction :=
        AffineSubspace.vsub_mem_direction (subset_affineSpan ℝ C hy) hxA
      rw [Submodule.finrank_eq_zero.mp hzero, Submodule.mem_bot] at hd
      simpa using sub_eq_zero.mp hd
    · have hone : Module.finrank ℝ A.direction = 1 := by omega
      have hbot : A.direction ≠ ⊥ := fun h => hzero (Submodule.finrank_eq_zero.mpr h)
      obtain ⟨d, hd, hd0⟩ := A.direction.ne_bot_iff.mp hbot
      let d' : A.direction := ⟨d, hd⟩
      have hd' : d' ≠ 0 := fun h => hd0 (congrArg Subtype.val h)
      refine ⟨x, d, hd0, fun y hy => ?_⟩
      have hy' : y - x ∈ A.direction :=
        AffineSubspace.vsub_mem_direction (subset_affineSpan ℝ C hy) hxA
      obtain ⟨t, ht⟩ := (finrank_eq_one_iff_of_ne_zero' d' hd').mp hone ⟨y - x, hy'⟩
      have he : t • d = y - x := congrArg Subtype.val ht
      exact ⟨t, by rw [he, add_comm, sub_add_cancel]⟩
  · exact ⟨(0, 0), (1, 0), hunit, fun y hy => (hC ⟨y, hy⟩).elim⟩

/-- Ch. 2 → Ch. 6.4 bridge: under nonnegativity, convexity, no paid 2D flat, and no paid two-ended
chord for `v` on `[0, 1]^2`, any selector `F` supporting `shiftedUtility` on `closedSquare a`
that vanishes on `zeroSet a u` satisfies `NoPaidTwoEdgeOverlap a F`. -/
theorem noPaidTwoEdgeOverlap_of_noPaidTwoEndedChord
    {a : ℝ} {v : ℝ × ℝ → ℝ} {F : ℝ × ℝ → ℝ × ℝ}
    (hvNonneg : ∀ y ∈ F06FormalEconLab.Ch2.unitClosedSquare, 0 ≤ v y)
    (hvConv : ConvexOn ℝ F06FormalEconLab.Ch2.unitClosedSquare v)
    (hNo2D : ∀ (c₀ : ℝ) (p : ℝ × ℝ), p ≠ (0, 0) →
      F06FormalEconLab.Ch2.IsSupportingAffine v c₀ p →
      interior (F06FormalEconLab.Ch2.affineContactSet v c₀ p) = ∅)
    (hNoChord : ¬ F06FormalEconLab.Ch2.HasPaidTwoEndedChord v)
    (hSubgrad : ∀ x ∈ closedSquare a,
      IsSupportingSubgradOn (closedSquare a) (fun z => v (z.1 - a, z.2 - a)) x (F x))
    (hZeroOnZ : ∀ x ∈ closedSquare a,
      x ∈ zeroSet a (fun z => v (z.1 - a, z.2 - a)) → F x = (0, 0)) :
    NoPaidTwoEdgeOverlap a F := by
  intro e₁ e₂ he
  apply Set.disjoint_left.mpr
  rintro p ⟨⟨x₁, hx₁, hp₁⟩, hp⟩ ⟨⟨x₂, hx₂, hp₂⟩, _⟩
  have hp0 : p ≠ (0, 0) := hp
  let shift (x : ℝ × ℝ) := (x.1 - a, x.2 - a)
  have edge_boundary {e : SquareEdge} {x : ℝ × ℝ} (hx : x ∈ openEdge a e) :
      shift x ∈ unitBoundary := by
    cases e <;>
      change _ ∧ _ at hx <;>
      rcases hx with ⟨hf, hl, hu⟩ <;>
      refine ⟨⟨⟨?_, ?_⟩, ?_, ?_⟩, ?_⟩
    all_goals
      first
      | intro ⟨⟨hl', hu'⟩, hl'', hu''⟩
        dsimp [shift] at hl' hu' hl'' hu''
        linarith
      | dsimp [shift]
        linarith
  have hmid : (1 / 2 : ℝ) • shift x₁ + (1 / 2 : ℝ) • shift x₂ ∈ unitOpenSquare := by
    cases e₁ <;> cases e₂ <;> try contradiction
    all_goals
      change _ ∧ _ at hx₁ hx₂
      rcases hx₁ with ⟨hf₁, hl₁, hu₁⟩
      rcases hx₂ with ⟨hf₂, hl₂, hu₂⟩
      refine ⟨⟨?_, ?_⟩, ?_, ?_⟩ <;>
        simp only [shift, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd,
          smul_eq_mul] <;> linarith
  have hb₁ := edge_boundary hx₁
  have hb₂ := edge_boundary hx₂
  have hne : shift x₁ ≠ shift x₂ := by
    intro h
    rw [← h, ← add_smul] at hmid
    norm_num at hmid
    exact hb₁.2 hmid
  have closed_of_shift {x : ℝ × ℝ} (hx : shift x ∈ unitClosedSquare) :
      x ∈ closedSquare a := by
    have h := add_mem_closedSquare (a := a) hx
    convert h using 1; dsimp [shift]; apply Prod.ext <;> dsimp <;> ring
  have positive {x : ℝ × ℝ} (hx : shift x ∈ unitClosedSquare) (hFx : F x = p) :
      0 < v (shift x) := by
    have hx' := closed_of_shift hx
    refine lt_of_le_of_ne (hvNonneg _ hx) ?_
    intro h
    exact hp0 (hFx.symm.trans (hZeroOnZ x hx' ⟨hx', h.symm⟩))
  have support {x : ℝ × ℝ} (hx : shift x ∈ unitClosedSquare) (hFx : F x = p) :
      IsSupportingAffine v (v (shift x) - p.1 * (shift x).1 - p.2 * (shift x).2) p := by
    intro y hy
    have hs := (hSubgrad x (closed_of_shift hx)).2 _ (add_mem_closedSquare (a := a) hy)
    rw [hFx] at hs
    have hback : (a + y.1 - a, a + y.2 - a) = y := by
      apply Prod.ext <;> dsimp <;> ring
    dsimp only at hs
    rw [hback] at hs
    dsimp [shift]
    linarith only [hs]
  let c₀ := v (shift x₁) - p.1 * (shift x₁).1 - p.2 * (shift x₁).2
  have hs := support hb₁.1 hp₁
  have h₁ : shift x₁ ∈ affineContactSet v c₀ p := ⟨hb₁.1, by dsimp [c₀]; ring⟩
  have h₂ : shift x₂ ∈ affineContactSet v c₀ p := by
    refine ⟨hb₂.1, ?_⟩
    have hlo := hs _ hb₂.1
    have hhi := support hb₂.1 hp₂ _ hb₁.1
    dsimp [c₀] at *
    linarith only [hlo, hhi]
  have hconv : Convex ℝ (affineContactSet v c₀ p) := by
    intro x hx y hy r s hr hs' hrs
    have hxy := hvConv.1 hx.1 hy.1 hr hs' hrs
    have hlo := hs _ hxy
    have hhi := hvConv.2 hx.1 hy.1 hr hs' hrs
    rw [hx.2, hy.2] at hhi
    refine ⟨hxy, ?_⟩
    simp only [Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul] at *
    nlinarith only [hlo, hhi, congrArg (fun k : ℝ => c₀ * k) hrs]
  obtain ⟨x₀, d, hd, hline⟩ := collinear_of_convex_empty_interior hconv (hNo2D c₀ p hp0 hs)
  have hm := hconv h₁ h₂ (by norm_num : 0 ≤ (1 / 2 : ℝ))
    (by norm_num : 0 ≤ (1 / 2 : ℝ)) (by norm_num)
  have hseg := (paid_chord_contact_eq_segment_and_line_inter hvConv hs hd hline
    ⟨hm, hmid⟩ ⟨h₁, hb₁⟩ ⟨h₂, hb₂⟩ hne).1
  apply hNoChord
  refine ⟨c₀, p, hp0, hs, ?_, ⟨x₀, d, hd, hline⟩, ⟨_, hm, hmid⟩,
    _, ⟨h₁, hb₁⟩, _, ⟨h₂, hb₂⟩, hne⟩
  intro z hz
  have hze := hz.2
  rw [hseg] at hz
  obtain ⟨r, s, hr, hs', hrs, rfl⟩ := hz
  have hv₁ := positive hb₁.1 hp₁
  have hv₂ := positive hb₂.1 hp₂
  have hval : v (r • shift x₁ + s • shift x₂) = r * v (shift x₁) + s * v (shift x₂) := by
    rw [hze, h₁.2, h₂.2]
    simp only [Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
    nlinarith only [congrArg (fun k : ℝ => c₀ * k) hrs]
  rw [hval]
  rcases hr.eq_or_lt with h | h
  · have hs1 : s = 1 := by linarith
    simp [← h, hs1, hv₂]
  · exact add_pos_of_pos_of_nonneg (mul_pos h hv₁) (mul_nonneg hs' hv₂.le)

/-- Ch. 2 → Ch. 6.4 end-to-end acyclic theorem: for any `M : Ch2OriginalModel` grounded on 2D
`rochetChoneJ`, below the critical Ch. 2 threshold `a ≤ kappa (sSup (paidSWChordSums M.v))`,
`Ch64BridgeInputs M a ha` forces positive-area one-ended bunching. -/
theorem positiveAreaOneEndedBunching_below_ch2_threshold
    (M : F06FormalEconLab.Ch2.Ch2OriginalModel)
    {a : ℝ} (ha : 0 < a)
    (haLe : a ≤ F06FormalEconLab.Ch2.kappa (sSup (F06FormalEconLab.Ch2.paidSWChordSums M.v)))
    (B : Ch64BridgeInputs M a ha) :
    0 < volume (oneEndedBunchingRegion a (shiftedUtility M.v a)) := by
  let u := shiftedUtility M.v a
  let Z := zeroSet a u
  have hNoChord := (unique_critical_threshold_of_rochet_chone M).2.2.2.2.2.2.1 a ⟨ha, haLe⟩
  have hNonneg : ∀ x ∈ closedSquare a, 0 ≤ u x :=
    fun x hx => M.hNonneg a ha _ (sub_mem_unitClosedSquare hx)
  have hMono : CoordinatewiseMonoOn (closedSquare a) u := by
    intro x hx y hy h₁ h₂
    exact M.hMono a ha _ _ (sub_mem_unitClosedSquare hx) (sub_mem_unitClosedSquare hy)
      (sub_le_sub_right h₁ a) (sub_le_sub_right h₂ a)
  have hConvZ : Convex ℝ Z := by
    intro x hx y hy r s hr hs hrs
    have hxy : r • x + s • y ∈ closedSquare a :=
      ((convex_Icc a (a + 1)).prod (convex_Icc a (a + 1))) hx.1 hy.1 hr hs hrs
    have hshift :
        ((r • x + s • y).1 - a, (r • x + s • y).2 - a) =
          r • (x.1 - a, x.2 - a) + s • (y.1 - a, y.2 - a) := by
      apply Prod.ext <;>
        simp only [Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul] <;>
        nlinarith only [congrArg (fun k : ℝ => a * k) hrs]
    refine ⟨hxy, le_antisymm ?_ (hNonneg _ hxy)⟩
    change M.v a _ ≤ 0
    rw [hshift]
    have h := (M.hConv a ha).2 (sub_mem_unitClosedSquare hx.1)
      (sub_mem_unitClosedSquare hy.1) hr hs hrs
    have hx0 : M.v a (x.1 - a, x.2 - a) = 0 := hx.2
    have hy0 : M.v a (y.1 - a, y.2 - a) = 0 := hy.2
    simpa [hx0, hy0] using h
  have hClosedZ : IsClosed Z := by
    have hshift : Continuous (fun x : ℝ × ℝ => (x.1 - a, x.2 - a)) :=
      (continuous_fst.sub continuous_const).prodMk (continuous_snd.sub continuous_const)
    have hu : ContinuousOn u (closedSquare a) :=
      (M.hCont a ha).comp hshift.continuousOn (fun _ hx => sub_mem_unitClosedSquare hx)
    exact hu.preimage_isClosed_of_isClosed (isClosed_Icc.prod isClosed_Icc) isClosed_singleton
  have hSymmZ : CoordinateSwapInvariant Z := by
    intro x hx
    exact ⟨⟨hx.1.2, hx.1.1⟩, (M.hSymm a ha _ (sub_mem_unitClosedSquare hx.1)).trans hx.2⟩
  have hIntPos : 0 < volume (interior Z) := by
    obtain ⟨d, hd, hDiag⟩ := M.hZeroDiagNbhd a ha
    have hEndpoint : (a + d, a + d) ∈ closedSquare a :=
      ⟨⟨by linarith [hd.1], by linarith [hd.2]⟩, by linarith [hd.1], by linarith [hd.2]⟩
    have hZero : u (a + d, a + d) = 0 := by
      simpa [u, shiftedUtility, add_sub_cancel_left] using hDiag d ⟨hd.1.le, le_rfl⟩
    let S := Set.Ioo a (a + d) ×ˢ Set.Ioo a (a + d)
    have hOpen : IsOpen S := isOpen_Ioo.prod isOpen_Ioo
    have hSub : S ⊆ Z := by
      rintro x ⟨⟨hx₁, hx₂⟩, hx₃, hx₄⟩
      have hx : x ∈ closedSquare a :=
        ⟨⟨hx₁.le, hx₂.le.trans hEndpoint.1.2⟩, hx₃.le, hx₄.le.trans hEndpoint.2.2⟩
      exact ⟨hx, le_antisymm ((hMono x hx _ hEndpoint hx₂.le hx₄.le).trans_eq hZero)
        (hNonneg x hx)⟩
    have hNonempty : S.Nonempty := by
      have hm : a + d / 2 ∈ Set.Ioo a (a + d) := ⟨by linarith [hd.1], by linarith [hd.1]⟩
      exact ⟨(a + d / 2, a + d / 2), hm, hm⟩
    exact (hOpen.measure_pos volume hNonempty).trans_le
      (measure_mono (interior_maximal hSub hOpen))
  let H : Ch64ExternalHypotheses a :=
    { u := u
      hNonneg := hNonneg
      hMono := hMono
      hConvZ := hConvZ
      hClosedZ := hClosedZ
      hSymmZ := hSymmZ
      hMRZ_CorA7_Dichotomy := Or.inl hIntPos
      hMRZ_Prop24_CorA8_ZeroAreaBound := B.hMRZ_Prop24_CorA8_ZeroAreaBound
      hNoOneEndedBranch := fun h => by
        let br := B.hNoOneEndedBranch h
        have hZero := zeroGradient_on_zeroSet_of_continuousOn hConvZ
          (fun _ hx => hx.1) hIntPos br.hContF br.hZeroOnInterior
        exact
          { F := br.F
            hContF := br.hContF
            hMeasF := br.hMeasF
            hSubgrad := br.hSubgrad
            hZeroOnInterior := br.hZeroOnInterior
            hNoTwoEdge := noPaidTwoEdgeOverlap_of_noPaidTwoEndedChord (M.hNonneg a ha)
              (M.hConv a ha) (M.hNoPaid2DFace a ha) hNoChord br.hSubgrad
              (fun x _ hx => hZero x hx)
            boundaryOffZMeasure := br.boundaryOffZMeasure
            instFiniteBoundary := br.instFiniteBoundary
            b := br.b
            hBoundaryOffZ := br.hBoundaryOffZ
            hIntegrableG := br.hIntegrableG
            hBoundaryPushforwardZero := br.hBoundaryPushforwardZero
            hWestPushforwardAC := br.hWestPushforwardAC } }
  exact positiveAreaOneEndedBunching ha H

end F06FormalEconLab.Bridges
