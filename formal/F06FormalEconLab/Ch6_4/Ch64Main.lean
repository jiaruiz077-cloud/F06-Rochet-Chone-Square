import Mathlib.MeasureTheory.Measure.Haar.Unique
import Mathlib.Analysis.Convex.Topology
import F06FormalEconLab.Ch6_4.Ch64MainDefs
import F06FormalEconLab.Ch6_4.OpenEdgeFlux
import F06FormalEconLab.Ch6_4.Pushforward

namespace F06FormalEconLab.Ch6_4
open MeasureTheory

/-- Lemma 6.4.1a: Coordinate-swap symmetry eliminates the boundary-only MRZ Corollary A.7 branch. -/
theorem zeroSet_interior_pos_of_squareSymmetry
    {a : ℝ} {Z : Set (ℝ × ℝ)}
    (hSub : Z ⊆ closedSquare a)
    (hConv : Convex ℝ Z)
    (hSymm : CoordinateSwapInvariant Z)
    (hDichotomy :
      0 < volume (interior Z) ∨
      (Z ⊆ squareBoundary a ∧ ∃ e : SquareEdge, (Z ∩ openEdge a e).Nonempty)) :
    0 < volume (interior Z) := by
  rcases hDichotomy with hPos | ⟨hBoundary, e, p, hp, hEdge⟩
  · exact hPos
  have hpSq := hSub hp
  obtain ⟨⟨hx0, hx1⟩, hy0, hy1⟩ := hpSq
  have hMid := hConv hp (hSymm p hp) (a := (1 / 2 : ℝ)) (b := (1 / 2 : ℝ))
    (by norm_num) (by norm_num) (by norm_num)
  apply ((hBoundary hMid).2 _).elim
  have hSum : 2 * a < p.1 + p.2 ∧ p.1 + p.2 < 2 * (a + 1) := by
    cases e <;> simp only [openEdge, Set.mem_ofPred_eq, Set.mem_Ioo] at hEdge <;>
      obtain ⟨he, hl, hu⟩ := hEdge <;> constructor <;> linarith
  obtain ⟨hl, hu⟩ := hSum
  change
    ((1 / 2 : ℝ) * p.1 + (1 / 2 : ℝ) * p.2 ∈ Set.Ioo a (a + 1)) ∧
    ((1 / 2 : ℝ) * p.2 + (1 / 2 : ℝ) * p.1 ∈ Set.Ioo a (a + 1))
  exact ⟨⟨by linarith, by linarith⟩, by linarith, by linarith⟩

/-- Continuity of `F` on `closedSquare a` propagates `F = 0` from `interior Z` to all of convex `Z`. -/
theorem zeroGradient_on_zeroSet_of_continuousOn
    {a : ℝ} {Z : Set (ℝ × ℝ)} {F : ℝ × ℝ → ℝ × ℝ}
    (hConvZ : Convex ℝ Z)
    (hSub : Z ⊆ closedSquare a)
    (hIntPos : 0 < volume (interior Z))
    (hCont : ContinuousOn F (closedSquare a))
    (hZeroInt : ∀ x ∈ interior Z, F x = (0, 0)) :
    ∀ x ∈ Z, F x = (0, 0) := by
  have hNonempty : (interior Z).Nonempty := by
    by_contra! h
    simp [h] at hIntPos
  have hClosure : Z ⊆ closure (interior Z) := by
    rw [hConvZ.closure_interior_eq_closure_of_nonempty_interior hNonempty]
    exact subset_closure
  have hEq : Set.EqOn F (fun _ => (0, 0)) (interior Z) := hZeroInt
  exact hEq.of_subset_closure (hCont.mono hSub) continuousOn_const interior_subset hClosure

/-- Lemma 6.4.4a geometric hull: convex swap-invariant `Z` containing the closed west edge contains the lower-left triangle. -/
theorem lowerLeftTriangle_subset_of_westEdge
    {a : ℝ} {Z : Set (ℝ × ℝ)}
    (hConv : Convex ℝ Z)
    (hSymm : CoordinateSwapInvariant Z)
    (hWest : westClosedEdge a ⊆ Z) :
    lowerLeftTriangle a ⊆ Z := by
  intro x hx
  obtain ⟨hx0, hy0, hsum⟩ := hx
  let d := (x.1 - a) + (x.2 - a)
  have hd0 : 0 ≤ d := by dsimp [d]; linarith
  have hd1 : d ≤ 1 := hsum
  have hWestPoint : (a, a + d) ∈ Z :=
    hWest ⟨rfl, by change a ≤ a + d; linarith, by change a + d ≤ a + 1; linarith⟩
  by_cases hd : d = 0
  · have hx1 : x.1 = a := by dsimp [d] at hd; linarith
    have hx2 : x.2 = a := by dsimp [d] at hd; linarith
    have hxCorner : x = (a, a) := Prod.ext hx1 hx2
    simpa only [hd, add_zero, hxCorner] using hWestPoint
  have hdPos := lt_of_le_of_ne hd0 (Ne.symm hd)
  let t := (x.1 - a) / d
  have ht0 : 0 ≤ t := div_nonneg (sub_nonneg.mpr hx0) hd0
  have ht1 : t ≤ 1 := (div_le_one hdPos).2 (by dsimp [d]; linarith)
  have htd : t * d = x.1 - a := div_mul_cancel₀ _ hd
  have hCombo := hConv hWestPoint (hSymm _ hWestPoint) (a := 1 - t) (b := t)
    (sub_nonneg.mpr ht1) ht0 (by ring)
  have hPoint : (1 - t) • (a, a + d) + t • (a + d, a) = x := by
    apply Prod.ext
    · change (1 - t) * a + t * (a + d) = x.1
      nlinarith only [htd]
    · change (1 - t) * (a + d) + t * a = x.2
      have hdEq : d = x.1 - a + (x.2 - a) := rfl
      nlinarith only [htd, hdEq]
  rwa [hPoint] at hCombo

/-- Lemma 6.4.4a area bound: the lower-left right triangle of `[a, a+1]^2` has 2D Lebesgue measure at least `1/2`. -/
theorem half_le_volume_lowerLeftTriangle (a : ℝ) :
    ENNReal.ofReal (1 / 2) ≤ volume (lowerLeftTriangle a) := by
  have hCover : closedSquare a ⊆ lowerLeftTriangle a ∪ reflectDiag a ⁻¹' lowerLeftTriangle a := by
    intro x hx
    obtain ⟨⟨hx0, hx1⟩, hy0, hy1⟩ := hx
    by_cases h : (x.1 - a) + (x.2 - a) ≤ 1
    · exact Or.inl ⟨hx0, hy0, h⟩
    · right
      change a ≤ 2 * a + 1 - x.1 ∧ a ≤ 2 * a + 1 - x.2 ∧
        (2 * a + 1 - x.1 - a) + (2 * a + 1 - x.2 - a) ≤ 1
      exact ⟨by linarith, by linarith, by linarith⟩
  have hTriangle : MeasurableSet (lowerLeftTriangle a) := by
    have hSum : Continuous (fun x : ℝ × ℝ => (x.1 - a) + (x.2 - a)) :=
      (continuous_fst.sub continuous_const).add (continuous_snd.sub continuous_const)
    exact ((isClosed_le continuous_const continuous_fst).inter
      ((isClosed_le continuous_const continuous_snd).inter
        (isClosed_le hSum continuous_const))).measurableSet
  have hReflect : MeasurePreserving (reflectDiag a) volume volume := by
    rw [Measure.volume_eq_prod]
    have h := (volume : Measure ℝ).measurePreserving_sub_left (2 * a + 1)
    exact h.prod h
  have hSquare : volume (closedSquare a) = 1 := by
    rw [closedSquare, Measure.volume_eq_prod, Measure.prod_prod, Real.volume_Icc]
    simp
  have hArea := (measure_mono (μ := volume) hCover).trans (measure_union_le _ _)
  rw [hSquare, hReflect.measure_preimage hTriangle.nullMeasurableSet] at hArea
  by_contra! h
  have hDouble := ENNReal.add_lt_add h h
  rw [← ENNReal.ofReal_add (by norm_num) (by norm_num)] at hDouble
  norm_num at hDouble
  exact (not_lt_of_ge hArea) hDouble

/-- Lemma 6.4.4a exclusion: `|Z| ≤ 1/3` rules out `westClosedEdge a ⊆ Z` for convex swap-invariant `Z`. -/
theorem westClosedEdge_not_subset_of_area_le_one_third
    {a : ℝ} {Z : Set (ℝ × ℝ)}
    (hConv : Convex ℝ Z)
    (hSymm : CoordinateSwapInvariant Z)
    (hArea : volume Z ≤ ENNReal.ofReal (1 / 3)) :
    ¬ (westClosedEdge a ⊆ Z) := by
  intro hWest
  have h := (half_le_volume_lowerLeftTriangle a).trans
    ((measure_mono (lowerLeftTriangle_subset_of_westEdge hConv hSymm hWest)).trans hArea)
  rw [ENNReal.ofReal_le_ofReal_iff (by norm_num)] at h
  norm_num at h

/-- Lemma 6.4.4a intercept bounds: `c = westIntercept a (zeroSet a u)` satisfies `0 < c < 1` and `(a, a + s) ∈ zeroSet a u` on `(0, c)`. -/
theorem westIntercept_mem_Ioo_and_zeroBelow
    {a : ℝ} {u : ℝ × ℝ → ℝ}
    (hNonneg : ∀ x ∈ closedSquare a, 0 ≤ u x)
    (hMono : CoordinatewiseMonoOn (closedSquare a) u)
    (hConvZ : Convex ℝ (zeroSet a u))
    (hClosedZ : IsClosed (zeroSet a u))
    (hSymmZ : CoordinateSwapInvariant (zeroSet a u))
    (hIntPos : 0 < volume (interior (zeroSet a u)))
    (hArea : volume (zeroSet a u) ≤ ENNReal.ofReal (1 / 3)) :
    0 < westIntercept a (zeroSet a u) ∧
    westIntercept a (zeroSet a u) < 1 ∧
    ∀ s ∈ Set.Ioo (0 : ℝ) (westIntercept a (zeroSet a u)), (a, a + s) ∈ zeroSet a u := by
  have hNonempty : (interior (zeroSet a u)).Nonempty := by
    by_contra! h
    simp [h] at hIntPos
  obtain ⟨p, hp⟩ := hNonempty
  have hpZ := interior_subset hp
  have hpOpen : p ∈ openSquare a := by
    have hSub : zeroSet a u ⊆ closedSquare a := fun _ hx => hx.1
    simpa only [closedSquare, openSquare, interior_prod_eq, interior_Icc] using interior_mono hSub hp
  obtain ⟨⟨hp10, _⟩, hp20, hp21⟩ := hpOpen
  let westPoint : ℝ → ℝ × ℝ := fun s => (a, a + s)
  have hWestSquare (s : ℝ) (hs : s ∈ Set.Icc (0 : ℝ) 1) :
      westPoint s ∈ closedSquare a :=
    ⟨⟨le_rfl, by linarith⟩, by linarith [hs.1], by linarith [hs.2]⟩
  have hZeroOfLe {x y : ℝ × ℝ} (hx : x ∈ closedSquare a) (hy : y ∈ zeroSet a u)
      (h1 : x.1 ≤ y.1) (h2 : x.2 ≤ y.2) : x ∈ zeroSet a u :=
    ⟨hx, le_antisymm ((hMono x hx y hy.1 h1 h2).trans_eq hy.2) (hNonneg x hx)⟩
  let heights := Set.Icc (0 : ℝ) 1 ∩ westPoint ⁻¹' zeroSet a u
  have hHeight : p.2 - a ∈ heights := by
    have hs : p.2 - a ∈ Set.Icc (0 : ℝ) 1 := ⟨by linarith, by linarith⟩
    exact ⟨hs, hZeroOfLe (hWestSquare _ hs) hpZ hp10.le (by change a + (p.2 - a) ≤ p.2; linarith)⟩
  have hBound : BddAbove heights := ⟨1, fun _ hs => hs.1.2⟩
  have hClosed : IsClosed heights :=
    isClosed_Icc.inter (hClosedZ.preimage (continuous_const.prodMk (continuous_const.add continuous_id)))
  let c := westIntercept a (zeroSet a u)
  have hcMem : c ∈ heights := hClosed.csSup_mem ⟨_, hHeight⟩ hBound
  have hc0 : 0 < c := (sub_pos.mpr hp20).trans_le (le_csSup hBound hHeight)
  have hc1 : c < 1 := by
    refine lt_of_le_of_ne hcMem.1.2 ?_
    intro hc
    apply westClosedEdge_not_subset_of_area_le_one_third hConvZ hSymmZ hArea
    intro x hx
    obtain ⟨hx1, hx20, hx21⟩ := hx
    exact hZeroOfLe ⟨⟨hx1.ge, by linarith⟩, hx20, hx21⟩ hcMem.2
      hx1.le (by change x.2 ≤ a + c; simpa [hc] using hx21)
  refine ⟨hc0, hc1, fun s hs => ?_⟩
  exact hZeroOfLe (hWestSquare s ⟨hs.1.le, (hs.2.trans hc1).le⟩) hcMem.2
    le_rfl (by change a + s ≤ a + c; exact add_le_add_right hs.2.le a)

/-- Chapter 6.4 End-to-End Conditional Main Theorem: positive-area one-ended bunching for `0 < a`
under explicit external MRZ / regularity / no-paid-two-ended-chord hypotheses. -/
theorem positiveAreaOneEndedBunching
    {a : ℝ} (ha : 0 < a)
    (H : Ch64ExternalHypotheses a) :
    0 < volume (oneEndedBunchingRegion a H.u) := by
  have hSub : zeroSet a H.u ⊆ closedSquare a := fun _ hx => hx.1
  have hIntPos := zeroSet_interior_pos_of_squareSymmetry hSub H.hConvZ H.hSymmZ
    H.hMRZ_CorA7_Dichotomy
  obtain ⟨hc0, hc1, hZeroBelow⟩ :=
    westIntercept_mem_Ioo_and_zeroBelow H.hNonneg H.hMono H.hConvZ H.hClosedZ H.hSymmZ
      hIntPos (H.hMRZ_Prop24_CorA8_ZeroAreaBound hIntPos)
  by_contra! h
  let B := H.hNoOneEndedBranch (nonpos_iff_eq_zero.mp h)
  let _ : IsFiniteMeasure B.boundaryOffZMeasure := B.instFiniteBoundary
  have hZeroOnZ := zeroGradient_on_zeroSet_of_continuousOn H.hConvZ hSub hIntPos
    B.hContF B.hZeroOnInterior
  have hHasZero : ∃ z ∈ closedSquare a, H.u z = 0 := by
    have hz := hZeroBelow (westIntercept a (zeroSet a H.u) / 2)
      ⟨half_pos hc0, half_lt_self hc0⟩
    exact ⟨_, hz.1, hz.2⟩
  have hPaidBoundary : ∀ᵐ x ∂B.boundaryOffZMeasure,
      ∃ e : SquareEdge, x ∈ openEdge a e ∧ B.F x ≠ (0, 0) ∧
        B.b x = edgeFluxDensity a e B.F x := by
    filter_upwards [B.hBoundaryOffZ] with x hx
    obtain ⟨e, hEdge, hOff, hb⟩ := hx
    have hxSq : x ∈ closedSquare a := by
      cases e <;> simp only [openEdge, Set.mem_ofPred_eq, Set.mem_Ioo] at hEdge <;>
        rcases hEdge with ⟨he, hl, hu⟩ <;>
        exact ⟨⟨by linarith, by linarith⟩, by linarith, by linarith⟩
    refine ⟨e, hEdge, fun hFx => hOff ⟨hxSq, ?_⟩, hb⟩
    exact zeroUtility_of_zeroAllocation H.hNonneg hHasZero hxSq (B.hSubgrad x hxSq).2 hFx
  have hFlux := boundaryFlux_ae_zero_of_noTwoEdgeOverlap B.boundaryOffZMeasure
    B.F B.b B.hContF B.hMeasF B.hNoTwoEdge hPaidBoundary B.hIntegrableG B.hBoundaryPushforwardZero
  let c := westIntercept a (zeroSet a H.u)
  let westPoint : ℝ → ℝ × ℝ := fun s => (a, a + s)
  have hWestMeas : Measurable westPoint :=
    (continuous_const.prodMk (continuous_const.add continuous_id)).measurable
  have hWest : ∀ᵐ s ∂(volume.restrict (Set.Ioo c 1)),
      B.b (westPoint s) = 0 ∧ ∃ e : SquareEdge, westPoint s ∈ openEdge a e ∧
        westPoint s ∉ zeroSet a H.u ∧ B.b (westPoint s) = edgeFluxDensity a e B.F (westPoint s) :=
    ae_of_ae_map hWestMeas.aemeasurable (B.hWestPushforwardAC.ae_le (hFlux.and B.hBoundaryOffZ))
  apply westEdge_contradiction_of_ae_zeroFlux ha hc0 hc1 B.hContF
  · intro s hs
    exact congrArg Prod.fst (hZeroOnZ _ (hZeroBelow s hs))
  · filter_upwards [hWest, ae_restrict_mem (μ := volume) measurableSet_Ioo] with s hs hInterval
    obtain ⟨hZero, e, hEdge, _, hb⟩ := hs
    have hs0 : 0 < s := hc0.trans hInterval.1
    have hs1 : s < 1 := hInterval.2
    have he : e = .west := by
      cases e
      · rfl
      all_goals
        exfalso
        simp only [westPoint, openEdge, Set.mem_ofPred_eq, Set.mem_Ioo] at hEdge
        linarith [hEdge.1]
    subst e
    exact hb.symm.trans hZero

/-- True bidirectional equivalence `F x = (0, 0) ↔ x ∈ zeroSet a u` on `closedSquare a`
under continuity of `F` on `closedSquare a`, global supporting subgradient, and nonempty interior of `Z`. -/
theorem zeroAllocation_iff_zeroUtility_on_closedSquare
    {a : ℝ} {u : ℝ × ℝ → ℝ} {F : ℝ × ℝ → ℝ × ℝ}
    (hNonneg : ∀ y ∈ closedSquare a, 0 ≤ u y)
    (hConvZ : Convex ℝ (zeroSet a u))
    (hIntPos : 0 < volume (interior (zeroSet a u)))
    (hCont : ContinuousOn F (closedSquare a))
    (hZeroInt : ∀ x ∈ interior (zeroSet a u), F x = (0, 0))
    (hSubgrad : ∀ x ∈ closedSquare a, IsSupportingSubgradOn (closedSquare a) u x (F x))
    {x : ℝ × ℝ} (hx : x ∈ closedSquare a) :
    F x = (0, 0) ↔ x ∈ zeroSet a u := by
  constructor
  · intro hFx
    have hHasZero : ∃ z ∈ closedSquare a, u z = 0 := by
      by_contra! h
      have hEmpty : interior (zeroSet a u) = ∅ := by
        ext z
        simp only [Set.mem_empty_iff_false, iff_false]
        intro hz
        have hzZ := interior_subset hz
        exact h z hzZ.1 hzZ.2
      simp [hEmpty] at hIntPos
    exact ⟨hx, zeroUtility_of_zeroAllocation hNonneg hHasZero hx (hSubgrad x hx).2 hFx⟩
  · exact zeroGradient_on_zeroSet_of_continuousOn hConvZ (fun _ hz => hz.1) hIntPos hCont hZeroInt x

end F06FormalEconLab.Ch6_4
