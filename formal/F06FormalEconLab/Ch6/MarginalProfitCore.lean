import F06FormalEconLab.Ch6.MarginalProfitDefs

namespace F06FormalEconLab.Ch6
open MeasureTheory
open F06FormalEconLab.Ch2

private theorem openSquareOpen : IsOpen unitOpenSquare := isOpen_Ioo.prod isOpen_Ioo

private theorem closedSquareCompact : IsCompact unitClosedSquare := isCompact_Icc.prod isCompact_Icc

private theorem openSquareSubset : unitOpenSquare ⊆ unitClosedSquare :=
  Set.prod_mono Set.Ioo_subset_Icc_self Set.Ioo_subset_Icc_self

private theorem squareVolume : volume unitOpenSquare = 1 := by
  rw [unitOpenSquare, Measure.volume_eq_prod, Measure.prod_prod, Real.volume_Ioo]
  norm_num

private theorem integrateShiftSquare (a : ℝ) :
    (∫ x in Set.Ioo (0 : ℝ) 1, (a + x)^2) = a^2 + a + 1/3 := by
  rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le zero_le_one]
  have hd (x : ℝ) : HasDerivAt (fun z : ℝ => (a + z)^3 / 3) ((a + x)^2) x := by
    convert (((hasDerivAt_id x).const_add a).pow 3).div_const 3 using 1 <;> simp [id_eq]
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ => hd x)
    ((continuous_const.add continuous_id).pow 2 |>.intervalIntegrable 0 1)]
  ring

/-- 1. Ch. 6 p. 20: Profit square completion `Π(a, u) = (a^2 + a + 1/3) - J_a(u)` on `Q = (0, 1)^2`,
maximization over `Ch2OriginalModel`'s globally Lipschitz convex nonnegative test class (`MRZ Lemma A.1`),
and maximization over arbitrary finite-energy convex nonnegative competitors approximable in `rochetChoneJ`
by the Lipschitz test class. -/
theorem rcProfit_eq_firstBest_sub_rochetChoneJ_and_max
    (M : Ch2OriginalModel) (a : ℝ) (u : ℝ × ℝ → ℝ) :
    ((1 / 2 : ℝ) * (∫ y in unitOpenSquare, ((a + y.1) ^ 2 + (a + y.2) ^ 2) ∂volume) =
      firstBestSurplus a) ∧
    (IntegrableOn (rcIntegrand a u) unitOpenSquare volume →
      rcProfit a u = firstBestSurplus a - rochetChoneJ a u) ∧
    (0 < a → ∀ φ : ℝ × ℝ → ℝ,
      ConvexOn ℝ unitClosedSquare φ → ContinuousOn φ unitClosedSquare →
      IsLipschitzOnSquare φ → (∀ y ∈ unitClosedSquare, 0 ≤ φ y) →
      rcProfit a φ ≤ rcProfit a (M.v a)) ∧
    (0 < a → IntegrableOn (rcIntegrand a u) unitOpenSquare volume →
      (∀ ε : ℝ, 0 < ε → ∃ φ : ℝ × ℝ → ℝ,
        ConvexOn ℝ unitClosedSquare φ ∧ ContinuousOn φ unitClosedSquare ∧
        IsLipschitzOnSquare φ ∧ (∀ y ∈ unitClosedSquare, 0 ≤ φ y) ∧
        rochetChoneJ a φ ≤ rochetChoneJ a u + ε) →
      rcProfit a u ≤ rcProfit a (M.v a)) := by
  let f : ℝ × ℝ → ℝ := fun y => (a + y.1)^2 + (a + y.2)^2
  have hc : IntegrableOn f unitOpenSquare volume :=
    (((continuous_const.add continuous_fst).pow 2).add
      ((continuous_const.add continuous_snd).pow 2)).continuousOn.integrableOn_compact
        closedSquareCompact |>.mono_set openSquareSubset
  have hi : IntegrableOn (fun x : ℝ => (a + x)^2) (Set.Ioo 0 1) :=
    ((continuous_const.add continuous_id).pow 2).continuousOn.integrableOn_Icc.mono_set
      Set.Ioo_subset_Icc_self
  have hvol : (volume : Measure ℝ).real (Set.Ioo 0 1) = 1 := by
    simp [Measure.real, Real.volume_Ioo]
  have hf : (1 / 2 : ℝ) * (∫ y in unitOpenSquare, f y) = firstBestSurplus a := by
    rw [unitOpenSquare, Measure.volume_eq_prod, setIntegral_prod _ hc]
    have he (x : ℝ) : (∫ y in Set.Ioo (0 : ℝ) 1, f (x,y)) =
        (a+x)^2 + firstBestSurplus a := by
      change (∫ y in Set.Ioo (0 : ℝ) 1, (a+x)^2 + (a+y)^2) = _
      rw [integral_add (integrable_const _) hi, setIntegral_const, hvol, one_smul,
        integrateShiftSquare]
      rfl
    simp_rw [he]
    rw [integral_add hi (integrable_const _), setIntegral_const, hvol, one_smul,
      integrateShiftSquare, firstBestSurplus]
    ring
  have hp (w : ℝ × ℝ → ℝ) (hw : IntegrableOn (rcIntegrand a w) unitOpenSquare volume) :
      rcProfit a w = firstBestSurplus a - rochetChoneJ a w := by
    have he : rcProfitIntegrand a w = fun y => (1/2 : ℝ) * f y - rcIntegrand a w y := by
      funext y
      unfold rcProfitIntegrand rcIntegrand f sqDist2D
      ring
    rw [rcProfit, he, integral_sub (hc.const_mul _) hw, integral_const_mul, hf, rochetChoneJ]
    rfl
  have hm (ha : 0 < a) (φ : ℝ × ℝ → ℝ) (hcv : ConvexOn ℝ unitClosedSquare φ)
      (hct : ContinuousOn φ unitClosedSquare) (hl : IsLipschitzOnSquare φ)
      (hn : ∀ y ∈ unitClosedSquare, 0 ≤ φ y) :
      rcProfit a φ ≤ rcProfit a (M.v a) := by
    have hiPair := M.hRCIntegrable _ Set.Subset.rfl openSquareOpen.measurableSet a ha.le
      (M.v a) φ (M.hConv a ha) (M.hCont a ha) (M.hLip a ha) hcv hct hl
    rw [hp φ hiPair.2.1, hp _ hiPair.1]
    exact sub_le_sub_left (M.hRCMinimizer a ha φ hcv hct hl hn) _
  refine ⟨hf, hp u, hm, ?_⟩
  intro ha hu happ
  apply le_of_forall_pos_le_add
  exact fun ε hε =>
    match happ ε hε with
    | ⟨φ, hcv, hct, hl, hn, hJ⟩ =>
      let hiPair := M.hRCIntegrable _ Set.Subset.rfl openSquareOpen.measurableSet a ha.le
        (M.v a) φ (M.hConv a ha) (M.hCont a ha) (M.hLip a ha) hcv hct hl
      calc
        rcProfit a u ≤ rcProfit a φ + ε := by linarith only [hp u hu, hp φ hiPair.2.1, hJ]
        _ ≤ rcProfit a (M.v a) + ε := add_le_add (hm ha φ hcv hct hl hn) le_rfl

private theorem sumContinuous : Continuous coordSum := continuous_fst.add continuous_snd

private theorem closedSquareClosed : IsClosed unitClosedSquare := isClosed_Icc.prod isClosed_Icc

private theorem zeroSetGeometry (M : Ch2OriginalModel) {a : ℝ} (ha : 0 < a) :
    let Z := unitZeroSet (M.v a)
    Convex ℝ Z ∧ IsClosed Z ∧
    (∀ y : ℝ × ℝ, (y.2, y.1) ∈ Z ↔ y ∈ Z) ∧
    0 < volume (interior Z) ∧
    (∀ x ∈ unitClosedSquare, ∀ y ∈ Z, x.1 ≤ y.1 → x.2 ≤ y.2 → x ∈ Z) := by
  let Z := unitZeroSet (M.v a)
  have hdown (x) (hx : x ∈ unitClosedSquare) (y) (hy : y ∈ Z)
      (h1 : x.1 ≤ y.1) (h2 : x.2 ≤ y.2) : x ∈ Z :=
    ⟨hx, le_antisymm ((M.hMono a ha x y hx hy.1 h1 h2).trans_eq hy.2) (M.hNonneg a ha x hx)⟩
  have he : Z = {x ∈ unitClosedSquare | M.v a x ≤ 0} := by
    ext x
    exact ⟨fun h => ⟨h.1, h.2.le⟩, fun h => ⟨h.1, h.2.antisymm (M.hNonneg a ha x h.1)⟩⟩
  refine ⟨?_, ?_, ?_, ?_, hdown⟩
  · change Convex ℝ Z
    rw [he]
    exact (M.hConv a ha).convex_le 0
  · exact (M.hCont a ha).preimage_isClosed_of_isClosed closedSquareClosed isClosed_singleton
  · intro y
    constructor
    · intro hy
      have hys : y ∈ unitClosedSquare := ⟨hy.1.2, hy.1.1⟩
      exact ⟨hys, (M.hSymm a ha y hys).symm.trans hy.2⟩
    · intro hy
      exact ⟨⟨hy.1.2, hy.1.1⟩, (M.hSymm a ha y hy.1).trans hy.2⟩
  · obtain ⟨d, hd, hz⟩ := M.hZeroDiagNbhd a ha
    let B := Set.Ioo (0 : ℝ) d ×ˢ Set.Ioo (0 : ℝ) d
    have ho : IsOpen B := isOpen_Ioo.prod isOpen_Ioo
    have hsub : B ⊆ Z := by
      intro x hx
      exact hdown x ⟨⟨hx.1.1.le, hx.1.2.le.trans hd.2.le⟩,
        ⟨hx.2.1.le, hx.2.2.le.trans hd.2.le⟩⟩ (d,d)
        ⟨⟨⟨hd.1.le, hd.2.le⟩, ⟨hd.1.le, hd.2.le⟩⟩, hz _ ⟨hd.1.le, le_rfl⟩⟩
        hx.1.2.le hx.2.2.le
    refine lt_of_lt_of_le ?_ (measure_mono (interior_maximal hsub ho))
    change 0 < (volume.prod volume) B
    simp [B, Measure.prod_prod, Real.volume_Ioo, hd.1]

private theorem upperComplementVolume {d : ℝ} (hd : d ∈ Set.Ico (0 : ℝ) 1) :
    volume (unitOpenSquare ∩ {x | 1+d < coordSum x}) = ENNReal.ofReal ((1-d)^2/2) := by
  let U := unitOpenSquare ∩ {x | 1+d < coordSum x}
  have hu : MeasurableSet U :=
    openSquareOpen.measurableSet.inter (isOpen_lt continuous_const sumContinuous).measurableSet
  change (volume.prod volume) U = _
  rw [Measure.prod_apply hu]
  have hs (x : ℝ) : volume (Prod.mk x ⁻¹' U) =
      (Set.Ioo d 1).indicator (fun z => ENNReal.ofReal (z-d)) x := by
    by_cases hx : x ∈ Set.Ioo d 1
    · rw [Set.indicator_of_mem hx]
      have he : Prod.mk x ⁻¹' U = Set.Ioo (1+d-x) 1 := by
        ext z
        change ((0 < x ∧ x < 1) ∧ (0 < z ∧ z < 1)) ∧ 1+d < x+z ↔ _
        constructor
        · intro h
          exact ⟨by linarith [h.2], h.1.2.2⟩
        · intro h
          exact ⟨⟨⟨hd.1.trans_lt hx.1, hx.2⟩, ⟨by linarith [h.1, hd.1, hx.2], h.2⟩⟩,
            by linarith [h.1]⟩
      rw [he, Real.volume_Ioo]
      congr 1
      ring
    · rw [Set.indicator_of_notMem hx]
      have he : Prod.mk x ⁻¹' U = ∅ := by
        apply Set.eq_empty_iff_forall_notMem.mpr
        intro z hz
        change ((0 < x ∧ x < 1) ∧ (0 < z ∧ z < 1)) ∧ 1+d < x+z at hz
        exact hx ⟨by linarith [hz.2, hz.1.2.2], hz.1.1.2⟩
      simp [he]
  simp_rw [hs]
  rw [lintegral_indicator measurableSet_Ioo]
  have hi : IntegrableOn (fun z : ℝ => z-d) (Set.Ioo d 1) :=
    (continuous_id.sub continuous_const).continuousOn.integrableOn_Icc.mono_set Set.Ioo_subset_Icc_self
  rw [← ofReal_integral_eq_lintegral_ofReal hi]
  · congr 1
    rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le hd.2.le]
    have hder (x : ℝ) : HasDerivAt (fun z : ℝ => (z-d)^2/2) (x-d) x := by
      convert (((hasDerivAt_id x).sub_const d).pow 2).div_const 2 using 1
      · rfl
      · change x-d = (2 : ℝ)*(x-d)^(2-1)*1/2
        ring
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ => hder x)
      ((continuous_id.sub continuous_const).intervalIntegrable d 1)]
    ring
  · filter_upwards [ae_restrict_mem measurableSet_Ioo] with x hx
    exact sub_nonneg.mpr hx.1.le

/-- 2. Ch. 6 §6.1: Zero set `Z = unitZeroSet (M.v a)` is closed, convex, swap-invariant, has positive interior
Lebesgue measure (`0 < volume (interior Z)`), and obeys the direct p. 21 upper-edge contradiction:
if `(0, 1) ∈ Z` with north/east boundary contact `[0, d] × {1} ⊆ Z` (`d ∈ [0, 1)`), convexity & symmetry put
`{y ∈ [0,1]^2 | y₁ + y₂ ≤ 1 + d} ⊆ Z` with `1 - (1 - d)^2/2 ≤ |Z|` and `1 < 3*(1 - (1-d)^2/2) + 2a - 2(a+1)d`;
moreover under `|Z| ≤ 1/3` (MRZ Prop 2.4 + Cor A.8), `Z` is disjoint from north/east edges, has intercept `c ∈ (0, 1)`,
and obeys `μ_a(Z) = 3|Z| + 2 a c`. -/
theorem ch6_zeroSet_disjoint_upperEdges_and_mu_mass_eq_one
    (M : Ch2OriginalModel) {a : ℝ} (ha : 0 < a) :
    let Z := unitZeroSet (M.v a)
    let c := F06FormalEconLab.Ch6_4.westIntercept 0 Z
    Z ⊆ unitClosedSquare ∧
    Convex ℝ Z ∧
    IsClosed Z ∧
    (∀ y : ℝ × ℝ, (y.2, y.1) ∈ Z ↔ y ∈ Z) ∧
    0 < volume (interior Z) ∧
    (∀ d ∈ Set.Ico (0 : ℝ) 1,
      (∀ t ∈ Set.Icc (0 : ℝ) d, (t, 1) ∈ Z ∧ (1, t) ∈ Z) →
      ENNReal.ofReal (1 - (1 - d) ^ 2 / 2) ≤ volume (Z ∩ unitOpenSquare) ∧
      1 < 3 * (1 - (1 - d) ^ 2 / 2) + 2 * a - 2 * (a + 1) * d) ∧
    (volume (Z ∩ unitOpenSquare) ≤ ENNReal.ofReal (1 / 3) →
      Disjoint Z {y ∈ unitClosedSquare | y.2 = 1} ∧
      Disjoint Z {y ∈ unitClosedSquare | y.1 = 1} ∧
      0 < c ∧ c < 1 ∧
      (∀ s ∈ Set.Icc (0 : ℝ) c, (0, s) ∈ Z ∧ (s, 0) ∈ Z) ∧
      (∀ s ∈ Set.Ioc c 1, (0, s) ∉ Z ∧ (s, 0) ∉ Z) ∧
      ch6Mu a Z = ENNReal.ofReal (3 * (volume (Z ∩ unitOpenSquare)).toReal + 2 * a * c) ∧
      ((ch6Mu a Z).toReal = 1 →
        3 * (volume (Z ∩ unitOpenSquare)).toReal + 2 * a * c = 1)) := by
  dsimp only
  let Z := unitZeroSet (M.v a)
  let c := F06FormalEconLab.Ch6_4.westIntercept 0 Z
  obtain ⟨hconv, hclosed, hswap, hpos, hdown⟩ := zeroSetGeometry M ha
  have westSquare (s : ℝ) (hs : s ∈ Set.Icc (0 : ℝ) 1) :
      (0,s) ∈ unitClosedSquare := ⟨⟨le_rfl, zero_le_one⟩, hs⟩
  have area (d : ℝ) (hd : d ∈ Set.Ico (0 : ℝ) 1)
      (hN : (d,1) ∈ Z) (hE : (1,d) ∈ Z) :
      ENNReal.ofReal (1-(1-d)^2/2) ≤ volume (Z ∩ unitOpenSquare) := by
    let U := unitOpenSquare ∩ {x | 1+d < coordSum x}
    have hu : MeasurableSet U :=
      openSquareOpen.measurableSet.inter (isOpen_lt continuous_const sumContinuous).measurableSet
    have hus : U ⊆ unitOpenSquare := Set.inter_subset_left
    have huf : volume U ≠ ⊤ := ne_top_of_le_ne_top (by simp [squareVolume]) (measure_mono hus)
    have hV : volume (unitOpenSquare \ U) ≤ 1 := by
      simpa only [squareVolume] using measure_mono (μ := volume) (Set.sdiff_subset (s := unitOpenSquare) (t := U))
    have hm := measure_sdiff hus hu.nullMeasurableSet huf
    rw [squareVolume, upperComplementVolume hd] at hm
    have hval : ENNReal.ofReal (1-(1-d)^2/2) = volume (unitOpenSquare \ U) := by
      have hq : 0 ≤ (1-d)^2/2 := by positivity
      have hqle : (1-d)^2/2 ≤ 1 := by
        nlinarith [mul_nonneg hd.1 (sub_nonneg.mpr hd.2.le)]
      rw [← ENNReal.ofReal_toReal (ne_top_of_le_ne_top (by simp) hV), hm,
        ENNReal.toReal_sub_of_le (by simpa using ENNReal.ofReal_le_ofReal hqle) (by simp),
        ENNReal.toReal_one, ENNReal.toReal_ofReal hq]
    rw [hval]
    apply measure_mono
    intro x hx
    obtain ⟨hxQ, hxU⟩ := hx
    have hxsum : coordSum x ≤ 1+d := le_of_not_gt fun h => hxU ⟨hxQ,h⟩
    let r := max x.1 d
    let weight := (r-d)/(1-d)
    have hr₀ : d ≤ r := le_max_right _ _
    have hr₁ : r ≤ 1 := max_le hxQ.1.2.le hd.2.le
    have hweight : 0 ≤ weight := div_nonneg (sub_nonneg.mpr hr₀) (by linarith [hd.2])
    have hweight₁ : weight ≤ 1 := (div_le_one (sub_pos.mpr hd.2)).2 (by linarith)
    have hmul : weight * (1-d) = r-d := div_mul_cancel₀ _ (sub_ne_zero.mpr hd.2.ne.symm)
    have hmix : (1-weight) • (d, (1 : ℝ)) + weight • (1,d) = (r, 1+d-r) := by
      apply Prod.ext
      · change (1-weight)*d + weight*1 = r
        nlinarith only [hmul]
      · change (1-weight)*1 + weight*d = 1+d-r
        nlinarith only [hmul]
    have hz : (r,1+d-r) ∈ Z := hmix ▸ hconv hN hE (sub_nonneg.mpr hweight₁) hweight (by ring)
    exact ⟨hdown x (openSquareSubset hxQ) _ hz (le_max_left _ _) (by
      change x.2 ≤ 1+d-max x.1 d
      change x.1+x.2 ≤ 1+d at hxsum
      rw [le_sub_iff_add_le, add_comm, ← max_add_add_right]
      exact max_le hxsum (by linarith [hxQ.2.2])), hxQ⟩
  refine ⟨fun _ hy => hy.1, hconv, hclosed, hswap, hpos, ?_, ?_⟩
  · intro d hd hh
    obtain ⟨hn, he⟩ := hh d ⟨hd.1, le_rfl⟩
    refine ⟨area d hd hn he, ?_⟩
    nlinarith [mul_pos (sub_pos.mpr hd.2) (show 0 < 1/2 + 3*d/2 + 2*a by linarith [hd.1])]
  · intro haZ
    have hn : (0, (1 : ℝ)) ∉ Z := by
      intro hn
      have hle := (area 0 (by norm_num) hn ((hswap (0,1)).2 hn)).trans haZ
      rw [ENNReal.ofReal_le_ofReal_iff (by norm_num)] at hle
      norm_num at hle
    have hdisN : Disjoint Z {y ∈ unitClosedSquare | y.2 = 1} := by
      refine Set.disjoint_left.mpr fun x hx hy => hn ?_
      exact hdown _ (westSquare 1 ⟨zero_le_one, le_rfl⟩) x hx hy.1.1.1 hy.2.ge
    have hdisE : Disjoint Z {y ∈ unitClosedSquare | y.1 = 1} := by
      refine Set.disjoint_left.mpr fun x hx hy => Set.disjoint_left.mp hdisN ((hswap x).2 hx) ?_
      exact ⟨⟨hy.1.2, hy.1.1⟩, hy.2⟩
    let H : Set ℝ := Set.Icc 0 1 ∩ (fun s : ℝ => ((0 : ℝ), s)) ⁻¹' Z
    have hH : IsClosed H := isClosed_Icc.inter (hclosed.preimage (continuous_const.prodMk continuous_id))
    have hbd : BddAbove H := ⟨1, fun _ hs => hs.1.2⟩
    obtain ⟨d, hd, hdiag⟩ := M.hZeroDiagNbhd a ha
    have hdH : d ∈ H := by
      have hd' : d ∈ Set.Icc (0 : ℝ) 1 := ⟨hd.1.le, hd.2.le⟩
      exact ⟨hd', hdown (0,d) (westSquare d hd') (d,d)
        ⟨⟨hd',hd'⟩, hdiag d ⟨hd.1.le, le_rfl⟩⟩ hd.1.le le_rfl⟩
    have hc : c = sSup H := by
      unfold c F06FormalEconLab.Ch6_4.westIntercept
      congr 1
      ext s
      change (s ∈ Set.Icc (0 : ℝ) 1 ∧ (0,0+s) ∈ Z) ↔
        (s ∈ Set.Icc (0 : ℝ) 1 ∧ (0,s) ∈ Z)
      rw [zero_add]
    have hcH : c ∈ H := hc.symm ▸ hH.csSup_mem ⟨d, hdH⟩ hbd
    have cle (s : ℝ) (hs : s ∈ H) : s ≤ c := hc.symm ▸ le_csSup hbd hs
    have hc0 : 0 < c := hd.1.trans_le (cle d hdH)
    have hc1 : c < 1 := lt_of_le_of_ne hcH.1.2 (fun h => hn (h ▸ hcH.2))
    have hbelow (s : ℝ) (hs : s ∈ Set.Icc (0 : ℝ) c) : (0,s) ∈ Z :=
      hdown _ (westSquare s ⟨hs.1, hs.2.trans hc1.le⟩) _ hcH.2 le_rfl hs.2
    have habove (s : ℝ) (hs : s ∈ Set.Ioc c 1) : (0,s) ∉ Z :=
      fun hz => hs.1.not_ge (cle s ⟨⟨hc0.le.trans hs.1.le, hs.2⟩, hz⟩)
    refine ⟨hdisN, hdisE, hc0, hc1,
      fun s hs => ⟨hbelow s hs, (hswap (0,s)).2 (hbelow s hs)⟩,
      fun s hs => ⟨habove s hs, fun hz => habove s hs ((hswap (0,s)).1 hz)⟩, ?_⟩
    have hwest : ((fun s : ℝ => ((0 : ℝ), s)) ⁻¹' Z) ∩ Set.Ioo 0 1 = Set.Ioc 0 c := by
      ext s
      change ((0,s) ∈ Z ∧ s ∈ Set.Ioo (0 : ℝ) 1) ↔ s ∈ Set.Ioc (0 : ℝ) c
      exact ⟨fun ⟨hz, hs⟩ => ⟨hs.1, cle s ⟨⟨hs.1.le, hs.2.le⟩, hz⟩⟩,
        fun hs => ⟨hbelow s ⟨hs.1.le, hs.2⟩, ⟨hs.1, hs.2.trans_lt hc1⟩⟩⟩
    have hsouth : ((fun s : ℝ => (s, (0 : ℝ))) ⁻¹' Z) ∩ Set.Ioo 0 1 = Set.Ioc 0 c := by
      rw [← hwest]
      ext s
      exact and_congr (hswap (0,s)) Iff.rfl
    have hZf : volume (Z ∩ unitOpenSquare) ≠ ⊤ :=
      ne_top_of_le_ne_top (by simp [squareVolume]) (measure_mono Set.inter_subset_right)
    have hmass : ch6Mu a Z = ENNReal.ofReal (3 * (volume (Z ∩ unitOpenSquare)).toReal + 2*a*c) := by
      rw [ch6Mu, add_apply, add_apply, smul_apply, smul_apply,
        smul_apply, Measure.restrict_apply hclosed.measurableSet,
        Measure.map_apply (f := fun s : ℝ => ((0 : ℝ), s)) (measurable_const.prodMk measurable_id) hclosed.measurableSet,
        Measure.map_apply (f := fun s : ℝ => (s, (0 : ℝ))) (measurable_id.prodMk measurable_const) hclosed.measurableSet,
        Measure.restrict_apply (hclosed.measurableSet.preimage (f := fun s : ℝ => ((0 : ℝ), s)) (measurable_const.prodMk measurable_id)),
        Measure.restrict_apply (hclosed.measurableSet.preimage (f := fun s : ℝ => (s, (0 : ℝ))) (measurable_id.prodMk measurable_const)),
        hwest, hsouth, Real.volume_Ioc, sub_zero]
      change ENNReal.ofReal 3 * _ + ENNReal.ofReal a * ENNReal.ofReal c +
        ENNReal.ofReal a * ENNReal.ofReal c = _
      nth_rw 1 [← ENNReal.ofReal_toReal hZf]
      rw [← ENNReal.ofReal_mul (by norm_num),
        ← ENNReal.ofReal_mul ha.le, ← ENNReal.ofReal_add (by positivity) (by positivity),
        ← ENNReal.ofReal_add (by positivity) (by positivity)]
      congr 1
      ring
    refine ⟨hmass, ?_⟩
    intro h
    rwa [hmass, ENNReal.toReal_ofReal (by positivity)] at h

private theorem firstVariationNonneg (M : Ch2OriginalModel) {a : ℝ} (ha : 0 < a)
    (φ : ℝ × ℝ → ℝ) (hvc : ConvexOn ℝ unitClosedSquare φ)
    (hct : ContinuousOn φ unitClosedSquare) (hl : IsLipschitzOnSquare φ)
    (hn : ∀ y ∈ unitClosedSquare, 0 ≤ φ y) :
    0 ≤ rcFirstVarOn unitOpenSquare a (M.v a) φ -
      rcFirstVarOn unitOpenSquare a (M.v a) (M.v a) := by
  let Q := unitOpenSquare
  let v := M.v a
  let A := rcFirstVarOn Q a v φ - rcFirstVarOn Q a v v
  let D := dirichletDiffOn Q v φ
  have hi := M.hRCIntegrable Q Set.Subset.rfl openSquareOpen.measurableSet a ha.le
    v φ (M.hConv a ha) (M.hCont a ha) (M.hLip a ha) hvc hct hl
  have hD : 0 ≤ D := (rcEnergyOn_bregman_identities hi).1
  change 0 ≤ A
  by_contra! hA
  let t := min (1/2 : ℝ) (-A/(D+1))
  have ht0 : 0 < t := lt_min (by norm_num) (div_pos (by linarith) (by linarith))
  have ht1 : t ≤ 1 := (min_le_left _ _).trans (by norm_num)
  have htD : t * (D+1) ≤ -A := (le_div_iff₀ (by linarith)).mp (min_le_right _ _)
  let w : ℝ × ℝ → ℝ := fun y => (1-t)*v y + t*φ y
  have hwc : ConvexOn ℝ unitClosedSquare w :=
    (ConvexOn.smul (sub_nonneg.mpr ht1) (M.hConv a ha)).add (ConvexOn.smul ht0.le hvc)
  have hwt : ContinuousOn w unitClosedSquare :=
    (continuousOn_const.mul (M.hCont a ha)).add (continuousOn_const.mul hct)
  have hwl : IsLipschitzOnSquare w := by
    obtain ⟨L, hL, hvL⟩ := M.hLip a ha
    obtain ⟨K, hK, hφK⟩ := hl
    refine ⟨(1-t)*L+t*K, by positivity, ?_⟩
    intro x hx y hy
    change |(1-t)*v x+t*φ x-((1-t)*v y+t*φ y)| ≤ _
    rw [show (1-t)*v x+t*φ x-((1-t)*v y+t*φ y) =
      (1-t)*(v x-v y)+t*(φ x-φ y) by ring]
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul, abs_mul, abs_of_nonneg (sub_nonneg.mpr ht1), abs_of_pos ht0, add_mul]
    simpa only [mul_assoc] using add_le_add
      (mul_le_mul_of_nonneg_left (hvL x hx y hy) (sub_nonneg.mpr ht1))
      (mul_le_mul_of_nonneg_left (hφK x hx y hy) ht0.le)
  have hwn (y) (hy : y ∈ unitClosedSquare) : 0 ≤ w y :=
    add_nonneg (mul_nonneg (sub_nonneg.mpr ht1) (M.hNonneg a ha y hy))
      (mul_nonneg ht0.le (hn y hy))
  have hwg : ∀ᵐ y ∂(volume.restrict Q),
      grad2D w y = (1-t) • grad2D v y + t • grad2D φ y := by
    filter_upwards [M.hRademacher v (M.hConv a ha) (M.hCont a ha) (M.hLip a ha),
      M.hRademacher φ hvc hct hl] with y hv hφ
    have hd := (hv.hasFDerivAt.const_mul (1-t)).add (hφ.hasFDerivAt.const_mul t)
    simp [grad2D, show fderiv ℝ w y = _ from hd.fderiv]
  have hwA : rcFirstVarOn Q a v w - rcFirstVarOn Q a v v = t*A := by
    have he : rcFirstVarOn Q a v w =
        (1-t)*rcFirstVarOn Q a v v + t*rcFirstVarOn Q a v φ := by
      unfold rcFirstVarOn
      rw [← integral_const_mul, ← integral_const_mul,
        ← integral_add (hi.2.2.2.1.const_mul _) (hi.2.2.1.const_mul _)]
      apply integral_congr_ae
      filter_upwards [hwg] with y hy
      simp only [rcFirstVarIntegrand, hy, w, Prod.fst_add, Prod.snd_add, Prod.smul_fst,
        Prod.smul_snd, smul_eq_mul]
      ring
    rw [he]
    change (1-t)*rcFirstVarOn Q a v v+t*rcFirstVarOn Q a v φ-rcFirstVarOn Q a v v =
      t*(rcFirstVarOn Q a v φ-rcFirstVarOn Q a v v)
    ring
  have hwD : dirichletDiffOn Q v w = t^2*D := by
    dsimp only [D, dirichletDiffOn]
    rw [← integral_const_mul]
    apply integral_congr_ae
    filter_upwards [hwg] with y hy
    simp only [sqDist2D, hy, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
    ring
  have hpair := M.hRCIntegrable Q Set.Subset.rfl openSquareOpen.measurableSet a ha.le
    v w (M.hConv a ha) (M.hCont a ha) (M.hLip a ha) hwc hwt hwl
  have he := (rcEnergyOn_bregman_identities hpair).2.1
  rw [hwA, hwD] at he
  have hmin := sub_nonneg.mpr (M.hRCMinimizer a ha w hwc hwt hwl hwn)
  change 0 ≤ rcEnergyOn Q a w - rcEnergyOn Q a v at hmin
  rw [he] at hmin
  have hneg : A + t*D/2 < 0 := by nlinarith [mul_nonneg ht0.le hD]
  nlinarith [mul_neg_of_pos_of_neg ht0 hneg]

/-- 3. Ch. 6 §6.2: First-order variational inequality, `‖∇v_a - ∇v_b‖_{L^2(Q)}^2 ≤ 2(b - a)^2`,
and bilateral envelope derivative `Π'(a) = ∫_Q (∂₁v_a + ∂₂v_a) dy` for all `a > 0`
derived directly from `M : Ch2OriginalModel` with zero additional assumptions. -/
theorem ch6_l2_grad_lipschitz_and_profit_envelope_deriv
    (M : Ch2OriginalModel) :
    (∀ {a : ℝ}, 0 < a → ∀ φ : ℝ × ℝ → ℝ,
      ConvexOn ℝ unitClosedSquare φ → ContinuousOn φ unitClosedSquare →
      IsLipschitzOnSquare φ → (∀ y ∈ unitClosedSquare, 0 ≤ φ y) →
      0 ≤ rcFirstVarOn unitOpenSquare a (M.v a) φ - rcFirstVarOn unitOpenSquare a (M.v a) (M.v a)) ∧
    (∀ {a b : ℝ}, 0 < a → 0 < b →
      dirichletDiffOn unitOpenSquare (M.v a) (M.v b) ≤ 2 * (b - a) ^ 2) ∧
    (∀ {a : ℝ}, 0 < a →
      HasDerivAt (fun t => rcProfit t (M.v t))
        (∫ y in unitOpenSquare, ((grad2D (M.v a) y).1 + (grad2D (M.v a) y).2) ∂volume) a) := by
  let Q := unitOpenSquare
  let P := fun (a : ℝ) => rcProfit a (M.v a)
  let g := fun (u : ℝ × ℝ → ℝ) y => (grad2D u y).1 + (grad2D u y).2
  let S := fun a => ∫ y in Q, g (M.v a) y
  have hi {a : ℝ} (ha : 0 ≤ a) {u v : ℝ × ℝ → ℝ}
      (huc : ConvexOn ℝ unitClosedSquare u) (hut : ContinuousOn u unitClosedSquare)
      (hul : IsLipschitzOnSquare u) (hvc : ConvexOn ℝ unitClosedSquare v)
      (hvt : ContinuousOn v unitClosedSquare) (hvl : IsLipschitzOnSquare v) :
      RCIntegrablePair Q a u v :=
    M.hRCIntegrable Q Set.Subset.rfl openSquareOpen.measurableSet a ha u v huc hut hul hvc hvt hvl
  have hpair {a b c : ℝ} (ha : 0 < a) (hb : 0 < b) (hc : 0 ≤ c) :
      RCIntegrablePair Q c (M.v a) (M.v b) :=
    hi hc (M.hConv a ha) (M.hCont a ha) (M.hLip a ha)
      (M.hConv b hb) (M.hCont b hb) (M.hLip b hb)
  let _ : IsFiniteMeasure (volume.restrict Q) := ⟨by rw [Measure.restrict_apply_univ]; simp [Q, squareVolume]⟩
  have hfit {a : ℝ} :
      IntegrableOn (fun y => ((a+y.1)^2 + (a+y.2)^2)/2) Q volume :=
    ((((continuous_const.add continuous_fst).pow 2).add
      ((continuous_const.add continuous_snd).pow 2)).div_const 2).continuousOn.integrableOn_compact
        closedSquareCompact |>.mono_set openSquareSubset
  have hprofit (a : ℝ) (u : ℝ × ℝ → ℝ) (hu : IntegrableOn (rcIntegrand a u) Q volume) :
      rcProfit a u = (∫ y in Q, ((a+y.1)^2 + (a+y.2)^2)/2) - rochetChoneJ a u := by
    have he : rcProfitIntegrand a u = fun y => ((a+y.1)^2 + (a+y.2)^2)/2 - rcIntegrand a u y := by
      funext y
      unfold rcProfitIntegrand rcIntegrand sqDist2D
      ring
    rw [rcProfit, he, integral_sub (hfit (a := a)) hu]
    rfl
  have hpi (a : ℝ) (u : ℝ × ℝ → ℝ) (hu : IntegrableOn (rcIntegrand a u) Q volume) :
      IntegrableOn (rcProfitIntegrand a u) Q volume := by
    apply (hfit (a := a) |>.sub hu).congr
    exact Filter.Eventually.of_forall fun y => by
      simp only [Pi.sub_apply]
      unfold rcProfitIntegrand rcIntegrand sqDist2D
      ring
  have hshift (a b : ℝ) (u : ℝ × ℝ → ℝ) (y : ℝ × ℝ) :
      rcProfitIntegrand b u y - rcProfitIntegrand a u y = (b-a)*g u y := by
    unfold rcProfitIntegrand g
    ring
  have hg {a : ℝ} (ha : 0 < a) : IntegrableOn (g (M.v a)) Q volume := by
    apply ((hpi 1 _ (hpair ha ha zero_le_one).1).sub
      (hpi 0 _ (hpair ha ha le_rfl).1)).congr
    exact Filter.Eventually.of_forall fun y => by simpa using hshift 0 1 (M.v a) y
  have hshiftIntegral {a b c : ℝ} (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) :
      rcProfit b (M.v c) - rcProfit a (M.v c) = (b-a)*S c := by
    unfold rcProfit S
    rw [← integral_sub (hpi _ _ (hpair hc hc hb.le).1) (hpi _ _ (hpair hc hc ha.le).1),
      ← integral_const_mul]
    exact integral_congr_ae (Filter.Eventually.of_forall (hshift a b _))
  have hmax {a b : ℝ} (ha : 0 < a) (hb : 0 < b) : rcProfit a (M.v b) ≤ P a := by
    change rcProfit a (M.v b) ≤ rcProfit a (M.v a)
    rw [hprofit a _ (hpair ha hb ha.le).2.1, hprofit a _ (hpair ha hb ha.le).1]
    exact sub_le_sub_left (M.hRCMinimizer a ha _ (M.hConv b hb) (M.hCont b hb)
      (M.hLip b hb) (M.hNonneg b hb)) _
  have hQ : (volume : Measure (ℝ × ℝ)).real Q = 1 := by simp [Measure.real, Q, squareVolume]
  have hbound {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
      dirichletDiffOn Q (M.v a) (M.v b) ≤ 2*(b-a)^2 := by
    have hA := firstVariationNonneg M ha _ (M.hConv b hb) (M.hCont b hb) (M.hLip b hb)
      (M.hNonneg b hb)
    have hB := firstVariationNonneg M hb _ (M.hConv a ha) (M.hCont a ha) (M.hLip a ha)
      (M.hNonneg a ha)
    have hia := hpair ha hb ha.le
    have hib := hpair hb ha hb.le
    have hn := add_nonneg hA hB
    unfold rcFirstVarOn at hn
    let f := rcFirstVarIntegrand a (M.v a) (M.v b) - rcFirstVarIntegrand a (M.v a) (M.v a)
    let k := rcFirstVarIntegrand b (M.v b) (M.v a) - rcFirstVarIntegrand b (M.v b) (M.v b)
    have hf : Integrable f (volume.restrict Q) := hia.2.2.1.sub hia.2.2.2.1
    have hk : Integrable k (volume.restrict Q) := hib.2.2.1.sub hib.2.2.2.1
    rw [← integral_sub hia.2.2.1 hia.2.2.2.1,
      ← integral_sub hib.2.2.1 hib.2.2.2.1] at hn
    change 0 ≤ (∫ y in Q, f y) + ∫ y in Q, k y at hn
    rw [← integral_add hf hk] at hn
    have hle := integral_mono_ae
      (hf.add hk)
      ((integrable_const ((b-a)^2)).sub (hia.2.2.2.2.2.2.const_mul (1/2 : ℝ)))
      (Filter.Eventually.of_forall fun y => by
        simp only [f, k, Pi.add_apply, Pi.sub_apply]
        unfold rcFirstVarIntegrand sqDist2D
        nlinarith only [sq_nonneg ((grad2D (M.v b) y).1-(grad2D (M.v a) y).1-(b-a)),
          sq_nonneg ((grad2D (M.v b) y).2-(grad2D (M.v a) y).2-(b-a))])
    simp only [Pi.sub_apply, Pi.add_apply] at hle
    rw [integral_sub (integrable_const _) (hia.2.2.2.2.2.2.const_mul _),
      integral_const_mul, setIntegral_const, hQ, one_smul] at hle
    change _ ≤ (b-a)^2 - (1/2)*dirichletDiffOn Q (M.v a) (M.v b) at hle
    linarith
  refine ⟨fun ha => firstVariationNonneg M ha, fun ha hb => hbound ha hb, ?_⟩
  intro a ha
  change HasDerivAt P (S a) a
  rw [hasDerivAt_iff_isLittleO]
  apply Asymptotics.IsLittleO.of_bound
  intro ε hε
  refine Metric.eventually_nhds_iff.mpr ⟨min a (ε/2), lt_min ha (by positivity), ?_⟩
  intro b hdist
  rw [Real.dist_eq] at hdist
  have hb : 0 < b := by linarith [(abs_lt.mp (hdist.trans_le (min_le_left _ _))).1]
  have hcap : 2*|b-a| ≤ ε := by linarith [hdist.trans_le (min_le_right _ _)]
  have hlo : 0 ≤ P b - P a - (b-a)*S a := by
    have hs := hshiftIntegral ha hb ha
    change rcProfit b (M.v a) - P a = _ at hs
    linarith [hmax hb ha]
  have hhi : P b - P a - (b-a)*S a ≤ (b-a)*(S b - S a) := by
    have hs := hshiftIntegral ha hb hb
    change P b - rcProfit a (M.v b) = _ at hs
    linarith [hmax ha hb]
  have hiD := (hpair ha hb ha.le).2.2.2.2.2.2
  have hYoung : (b-a)*(S b-S a) ≤ 2*(b-a)^2 := by
    have hle := integral_mono_ae (((hg hb).sub (hg ha)).const_mul (b-a))
      ((hiD.const_mul (1/2 : ℝ)).add (integrable_const ((b-a)^2)))
      (Filter.Eventually.of_forall fun y => by
        simp only [Pi.add_apply, Pi.sub_apply]
        unfold g sqDist2D
        nlinarith only [sq_nonneg ((grad2D (M.v b) y).1-(grad2D (M.v a) y).1-(b-a)),
          sq_nonneg ((grad2D (M.v b) y).2-(grad2D (M.v a) y).2-(b-a))])
    simp only [Pi.sub_apply, Pi.add_apply] at hle
    rw [integral_const_mul, integral_add (hiD.const_mul _) (integrable_const _),
      integral_const_mul, setIntegral_const, hQ, one_smul] at hle
    rw [integral_sub (hg hb) (hg ha)] at hle
    change (b-a)*(S b-S a) ≤ (1/2)*dirichletDiffOn Q (M.v a) (M.v b) + (b-a)^2 at hle
    linarith [hbound ha hb]
  simp only [Real.norm_eq_abs, smul_eq_mul, abs_of_nonneg hlo]
  calc
    _ ≤ 2*(b-a)^2 := hhi.trans hYoung
    _ = (2*|b-a|)*|b-a| := by rw [mul_assoc, ← sq, sq_abs]
    _ ≤ ε*|b-a| := mul_le_mul_of_nonneg_right hcap (abs_nonneg _)

private theorem measurableWest : Measurable (fun x : ℝ => ((0 : ℝ), x)) :=
  measurable_const.prodMk measurable_id

private theorem measurableSouth : Measurable (fun x : ℝ => (x, (0 : ℝ))) :=
  measurable_id.prodMk measurable_const

private theorem muApply (a : ℝ) {S : Set (ℝ × ℝ)} (hS : MeasurableSet S) :
    ch6Mu a S = ENNReal.ofReal 3 * volume (S ∩ unitOpenSquare) +
      ENNReal.ofReal a * volume (((fun s : ℝ => ((0 : ℝ), s)) ⁻¹' S) ∩ Set.Ioo 0 1) +
      ENNReal.ofReal a * volume (((fun s : ℝ => (s, (0 : ℝ))) ⁻¹' S) ∩ Set.Ioo 0 1) := by
  rw [ch6Mu, add_apply, add_apply, smul_apply, smul_apply, smul_apply, Measure.restrict_apply hS,
    Measure.map_apply measurableWest hS, Measure.map_apply measurableSouth hS,
    Measure.restrict_apply (hS.preimage measurableWest),
    Measure.restrict_apply (hS.preimage measurableSouth)]
  rfl

private instance muFinite (a : ℝ) : IsFiniteMeasure (ch6Mu a) := by
  constructor
  rw [muApply a MeasurableSet.univ]
  simp only [Set.preimage_univ, Set.univ_inter, squareVolume, Real.volume_Ioo, sub_zero, mul_one]
  exact ENNReal.add_lt_top.mpr ⟨ENNReal.add_lt_top.mpr
    ⟨ENNReal.ofReal_lt_top, ENNReal.mul_lt_top ENNReal.ofReal_lt_top ENNReal.ofReal_lt_top⟩,
    ENNReal.mul_lt_top ENNReal.ofReal_lt_top ENNReal.ofReal_lt_top⟩

private theorem aeSquare (a : ℝ) : ∀ᵐ y ∂(ch6Mu a), y ∈ unitClosedSquare := by
  apply ae_iff.mpr
  change ch6Mu a unitClosedSquareᶜ = 0
  rw [muApply a closedSquareClosed.measurableSet.compl]
  have hQ : unitClosedSquareᶜ ∩ unitOpenSquare = ∅ := by
    exact Set.eq_empty_iff_forall_notMem.mpr fun _ hy => hy.1 (openSquareSubset hy.2)
  have hW : ((fun s : ℝ => ((0 : ℝ), s)) ⁻¹' unitClosedSquareᶜ) ∩ Set.Ioo 0 1 = ∅ :=
    Set.eq_empty_iff_forall_notMem.mpr fun _ hy =>
      hy.1 ⟨⟨le_rfl, zero_le_one⟩, Set.Ioo_subset_Icc_self hy.2⟩
  have hS : ((fun s : ℝ => (s, (0 : ℝ))) ⁻¹' unitClosedSquareᶜ) ∩ Set.Ioo 0 1 = ∅ :=
    Set.eq_empty_iff_forall_notMem.mpr fun _ hy =>
      hy.1 ⟨Set.Ioo_subset_Icc_self hy.2, ⟨le_rfl, zero_le_one⟩⟩
  rw [hQ, hW, hS]
  simp

private def sumSlice (r : ℝ) : ℝ := min 1 r - max 0 (r-1)

private theorem sumSliceContinuous : Continuous sumSlice := by
  unfold sumSlice
  fun_prop

private theorem squareSumMap :
    Measure.map coordSum (volume.restrict unitOpenSquare) =
      (volume : Measure ℝ).withDensity (fun r => ENNReal.ofReal (sumSlice r)) := by
  ext B hB
  rw [Measure.map_apply sumContinuous.measurable hB, Measure.restrict_apply
    (hB.preimage sumContinuous.measurable), withDensity_apply _ hB]
  let R : Set (ℝ × ℝ) := {z | z.1 ∈ B ∧ z.2 ∈ Set.Ioo (0 : ℝ) 1 ∧ z.1-z.2 ∈ Set.Ioo (0 : ℝ) 1}
  have hR : MeasurableSet R := (hB.preimage measurable_fst).inter
    ((measurableSet_Ioo.preimage measurable_snd).inter
      (measurableSet_Ioo.preimage (measurable_fst.sub measurable_snd)))
  have he : coordSum ⁻¹' B ∩ unitOpenSquare =
      (fun z : ℝ × ℝ => (z.1+z.2,z.2)) ⁻¹' R := by
    ext z
    change (z.1+z.2 ∈ B ∧ z.1 ∈ Set.Ioo (0 : ℝ) 1 ∧ z.2 ∈ Set.Ioo (0 : ℝ) 1) ↔
      (z.1+z.2 ∈ B ∧ z.2 ∈ Set.Ioo (0 : ℝ) 1 ∧ z.1+z.2-z.2 ∈ Set.Ioo (0 : ℝ) 1)
    simp [and_comm]
  rw [he, Measure.volume_eq_prod, (measurePreserving_add_prod volume volume).measure_preimage
    hR.nullMeasurableSet, Measure.prod_apply hR, ← lintegral_indicator hB]
  apply lintegral_congr
  intro r
  by_cases hr : r ∈ B
  · rw [Set.indicator_of_mem hr]
    have hs : Prod.mk r ⁻¹' R = Set.Ioo (max 0 (r-1)) (min 1 r) := by
      ext z
      change (r ∈ B ∧ (0 < z ∧ z < 1) ∧ (0 < r-z ∧ r-z < 1)) ↔
        (max 0 (r-1) < z ∧ z < min 1 r)
      simp only [hr, true_and, max_lt_iff, lt_min_iff]
      constructor <;> intro h <;> exact ⟨⟨h.1.1, by linarith [h.2.2]⟩, ⟨by linarith [h.1.2], by linarith [h.2.1]⟩⟩
    rw [hs, Real.volume_Ioo, sumSlice]
  · rw [Set.indicator_of_notMem hr]
    have hs : Prod.mk r ⁻¹' R = ∅ := Set.eq_empty_iff_forall_notMem.mpr fun _ hz => hr hz.1
    simp [hs]

private theorem muSumMap (a : ℝ) :
    Measure.map coordSum (ch6Mu a) =
      ENNReal.ofReal 3 • (volume : Measure ℝ).withDensity (fun r => ENNReal.ofReal (sumSlice r)) +
        ENNReal.ofReal a • volume.restrict (Set.Ioo 0 1) +
        ENNReal.ofReal a • volume.restrict (Set.Ioo 0 1) := by
  rw [ch6Mu, Measure.map_add _ _ sumContinuous.measurable, Measure.map_add _ _ sumContinuous.measurable]
  simp only [Measure.map_smul _ sumContinuous.measurable.aemeasurable, squareSumMap,
    Measure.map_map sumContinuous.measurable measurableWest,
    Measure.map_map sumContinuous.measurable measurableSouth]
  have hW : coordSum ∘ (fun x : ℝ => ((0 : ℝ), x)) = id := by
    funext x
    exact zero_add x
  have hS : coordSum ∘ (fun x : ℝ => (x, (0 : ℝ))) = id := by
    funext x
    exact add_zero x
  rw [hW, hS, Measure.map_id]

private theorem muSumMapLe {a : ℝ} (ha : 0 ≤ a) :
    Measure.map coordSum (ch6Mu a) ≤ ENNReal.ofReal (3+2*a) • (volume : Measure ℝ) := by
  rw [muSumMap]
  have hslice : (volume : Measure ℝ).withDensity (fun r => ENNReal.ofReal (sumSlice r)) ≤ volume := by
    have h := withDensity_mono (μ := (volume : Measure ℝ))
      (f := fun r => ENNReal.ofReal (sumSlice r)) (g := fun _ => 1)
      (Filter.Eventually.of_forall fun r => (ENNReal.ofReal_le_one).mpr (by
        unfold sumSlice
        linarith [min_le_left (1 : ℝ) r, le_max_left (0 : ℝ) (r-1)]))
    simpa [withDensity_const] using h
  have hcoeff : ENNReal.ofReal (3+2*a) = ENNReal.ofReal 3 + ENNReal.ofReal a + ENNReal.ofReal a := by
    rw [← ENNReal.ofReal_add (by norm_num) ha, ← ENNReal.ofReal_add (by positivity) ha]
    congr 1
    ring
  rw [hcoeff, add_smul, add_smul]
  apply Measure.le_iff.mpr
  intro B hB
  simp only [add_apply, smul_apply, smul_eq_mul]
  have hB₁ := Measure.le_iff.mp hslice B hB
  have hB₂ := Measure.le_iff.mp (Measure.restrict_le_self (μ := (volume : Measure ℝ)) (s := Set.Ioo 0 1)) B hB
  exact add_le_add (add_le_add (mul_le_mul_of_nonneg_left hB₁ zero_le) (mul_le_mul_of_nonneg_left hB₂ zero_le))
    (mul_le_mul_of_nonneg_left hB₂ zero_le)

private theorem muLevelNull (a r : ℝ) (ha : 0 ≤ a) :
    ch6Mu a {y | coordSum y = r} = 0 := by
  change ch6Mu a (coordSum ⁻¹' {r}) = 0
  rw [← Measure.map_apply sumContinuous.measurable (measurableSet_singleton r)]
  exact le_antisymm ((Measure.le_iff.mp (muSumMapLe ha) {r} (measurableSet_singleton r)).trans
    (by simp [smul_apply])) zero_le

private theorem triangleClosed (t : ℝ) : IsClosed (swTriangle t) :=
  closedSquareClosed.inter (isClosed_le sumContinuous continuous_const)

private theorem triangleSumMeasure (a : ℝ) {t : ℝ} (ht : t < 1) :
    Measure.map coordSum ((ch6Mu a).restrict (swTriangle t)) =
      ENNReal.ofReal 3 • ((volume : Measure ℝ).restrict (Set.Ioc 0 t)).withDensity
        (fun r => ENNReal.ofReal r) +
        ENNReal.ofReal a • volume.restrict (Set.Ioc 0 t) +
        ENNReal.ofReal a • volume.restrict (Set.Ioc 0 t) := by
  have he : swTriangle t =ᵐ[ch6Mu a] coordSum ⁻¹' Set.Iic t := by
    filter_upwards [aeSquare a] with y hy
    exact ⟨fun h => h.2, fun h => ⟨hy,h⟩⟩
  rw [Measure.restrict_congr_set he, ← Measure.restrict_map sumContinuous.measurable measurableSet_Iic,
    muSumMap, Measure.restrict_add, Measure.restrict_add,
    Measure.restrict_smul, Measure.restrict_smul,
    Measure.restrict_restrict measurableSet_Iic]
  have hi : Set.Iic t ∩ Set.Ioo (0 : ℝ) 1 = Set.Ioc 0 t := by
    ext r
    exact ⟨fun h => ⟨h.2.1,h.1⟩, fun h => ⟨h.2,h.1,h.2.trans_lt ht⟩⟩
  rw [hi]
  suffices h : ((volume : Measure ℝ).withDensity (fun r => ENNReal.ofReal (sumSlice r))).restrict
      (Set.Iic t) = ((volume : Measure ℝ).restrict (Set.Ioc 0 t)).withDensity
        (fun r => ENNReal.ofReal r) by rw [h]
  rw [restrict_withDensity measurableSet_Iic]
  ext B hB
  rw [withDensity_apply _ hB, withDensity_apply _ hB, Measure.restrict_restrict hB,
    Measure.restrict_restrict hB, ← lintegral_indicator (hB.inter measurableSet_Iic),
    ← lintegral_indicator (hB.inter measurableSet_Ioc)]
  apply lintegral_congr
  intro r
  by_cases hr : r ∈ B ∩ Set.Iic t
  · rw [Set.indicator_of_mem hr]
    by_cases hr₀ : 0 < r
    · rw [Set.indicator_of_mem (show r ∈ B ∩ Set.Ioc 0 t from ⟨hr.1, hr₀, hr.2⟩)]
      have hr₁ : r < 1 := hr.2.trans_lt ht
      simp [sumSlice, min_eq_right hr₁.le, max_eq_left (sub_nonpos.mpr hr₁.le)]
    · rw [Set.indicator_of_notMem (fun h : r ∈ B ∩ Set.Ioc 0 t => hr₀ h.2.1)]
      have hr₁ : r ≤ 1 := (le_of_not_gt hr₀).trans zero_le_one
      simp [sumSlice, min_eq_right hr₁, max_eq_left (sub_nonpos.mpr hr₁), ENNReal.ofReal_eq_zero.mpr (le_of_not_gt hr₀)]
  · rw [Set.indicator_of_notMem hr,
      Set.indicator_of_notMem (fun h : r ∈ B ∩ Set.Ioc 0 t => hr ⟨h.1,h.2.2⟩)]

private theorem triangleIntegral (a : ℝ) (ha : 0 ≤ a) {t : ℝ} (ht : t < 1)
    {f : ℝ → ℝ} (hf : Continuous f) :
    (∫ y in swTriangle t, f (coordSum y) ∂(ch6Mu a)) =
      3 * (∫ r in Set.Ioc 0 t, r*f r) + 2*a*(∫ r in Set.Ioc 0 t, f r) := by
  let μ := (volume : Measure ℝ).restrict (Set.Ioc 0 t)
  let ν := μ.withDensity (fun r => ENNReal.ofReal r)
  have hi : Integrable f μ := hf.integrableOn_Icc.mono_set Set.Ioc_subset_Icc_self
  have hν : ν ≤ μ := by
    have h := withDensity_mono (μ := μ) (g := fun _ => 1) (f := fun r => ENNReal.ofReal r)
      (by filter_upwards [ae_restrict_mem measurableSet_Ioc] with r hr
          exact ENNReal.ofReal_le_one.mpr (hr.2.trans ht.le))
    simpa [ν, withDensity_const] using h
  have hfi := hi.mono_measure hν
  rw [← integral_map sumContinuous.measurable.aemeasurable hf.aestronglyMeasurable,
    triangleSumMeasure a ht]
  rw [integral_add_measure ((hfi.smul_measure ENNReal.ofReal_ne_top).add_measure
      (hi.smul_measure ENNReal.ofReal_ne_top)) (hi.smul_measure ENNReal.ofReal_ne_top),
    integral_add_measure (hfi.smul_measure ENNReal.ofReal_ne_top) (hi.smul_measure ENNReal.ofReal_ne_top),
    integral_smul_measure, integral_smul_measure,
    ENNReal.toReal_ofReal ha, ENNReal.toReal_ofReal (by norm_num : 0 ≤ (3 : ℝ))]
  have hInt : (∫ r, f r ∂ν) = ∫ r in Set.Ioc 0 t, r*f r := by
    unfold ν
    rw [integral_withDensity_eq_integral_toReal_smul (f := fun r : ℝ => ENNReal.ofReal r)
      measurable_id.ennreal_ofReal
      (Filter.Eventually.of_forall fun _ => ENNReal.ofReal_lt_top) f]
    apply integral_congr_ae
    filter_upwards [ae_restrict_mem (μ := (volume : Measure ℝ)) measurableSet_Ioc] with r hr
    rw [ENNReal.toReal_ofReal hr.1.le, smul_eq_mul]
  rw [hInt]
  change 3 * (∫ r in Set.Ioc 0 t, r*f r) + a*(∫ r in Set.Ioc 0 t, f r) +
    a*(∫ r in Set.Ioc 0 t, f r) = _
  ring

private theorem cutoffLtOne {a : ℝ} (ha : 0 ≤ a) : exclCutoff a < 1 :=
  (exclCutoff_spec_and_kappa_inv ha).2.1.trans_lt
    ((Real.sqrt_lt (by norm_num) (by norm_num)).2 (by norm_num))

private theorem integralPowerIoc {t : ℝ} (ht : 0 ≤ t) (n : ℕ) :
    (∫ r in Set.Ioc 0 t, r^n) = t^(n+1)/(n+1) := by
  rw [← intervalIntegral.integral_of_le ht, integral_pow]
  simp

private theorem triangleMassMoment {a : ℝ} (ha : 0 ≤ a) :
    let t := exclCutoff a
    (ch6Mu a (swTriangle t)).toReal = 1 ∧
      (∫ y in swTriangle t, coordSum y ∂(ch6Mu a)) = t^3 + a*t^2 := by
  dsimp only
  let t := exclCutoff a
  have ht : 0 < t := (exclCutoff_spec_and_kappa_inv ha).1
  have ht₁ : t < 1 := cutoffLtOne ha
  have hq : 3/2*t^2 + 2*a*t = 1 := (exclCutoff_spec_and_kappa_inv ha).2.2.1
  have hlin : (∫ r in Set.Ioc 0 t, r) = t^2/2 := by
    have h := integralPowerIoc ht.le 1
    norm_num at h
    exact h
  have hquad : (∫ r in Set.Ioc 0 t, r*r) = t^3/3 := by
    have h := integralPowerIoc ht.le 2
    norm_num at h
    simpa only [pow_two] using h
  have hone : (∫ _ in Set.Ioc 0 t, (1 : ℝ)) = t := by
    rw [setIntegral_const, Measure.real, Real.volume_Ioc, sub_zero, ENNReal.toReal_ofReal ht.le, smul_eq_mul, mul_one]
  constructor
  · have he := triangleIntegral a ha ht₁ (f := fun _ => (1 : ℝ)) continuous_const
    simp only [mul_one] at he
    rw [setIntegral_const, smul_eq_mul, mul_one, hlin, hone] at he
    change (ch6Mu a (swTriangle t)).toReal = _ at he
    change (ch6Mu a (swTriangle t)).toReal = 1
    linarith
  · have he := triangleIntegral a ha ht₁ (f := id) continuous_id
    simp only [id_eq] at he
    rw [he, hquad, hlin]
    ring

private theorem excessSpend {a : ℝ} (ha : 0 ≤ a) {S : Set (ℝ × ℝ)}
    (hS : MeasurableSet S) (hsub : S ⊆ unitClosedSquare) (hm : (ch6Mu a S).toReal = 1) :
    2*a + (∫ y in S, coordSum y ∂(ch6Mu a)) - ch6MarginalProfitLowerBound a =
      ch6MarginalProfitExcess a S ∧ 0 ≤ ch6MarginalProfitExcess a S := by
  let t := exclCutoff a
  let T := swTriangle t
  let μ := ch6Mu a
  let f : ℝ × ℝ → ℝ := fun y => coordSum y - t
  have hT : MeasurableSet T := (triangleClosed t).measurableSet
  have hTS : T ⊆ unitClosedSquare := fun _ hy => hy.1
  have hmass : (μ T).toReal = 1 := (triangleMassMoment ha).1
  have hmoment : (∫ y in T, coordSum y ∂μ) = t^3+a*t^2 := (triangleMassMoment ha).2
  have hi : IntegrableOn f unitClosedSquare μ :=
    (sumContinuous.sub continuous_const).continuousOn.integrableOn_compact closedSquareCompact
  have hcoord : IntegrableOn coordSum unitClosedSquare μ :=
    sumContinuous.continuousOn.integrableOn_compact closedSquareCompact
  have hD : MeasurableSet (symmDiff S T) := hS.symmDiff hT
  have he (y : ℝ × ℝ) : (symmDiff S T).indicator (fun z => |f z|) y =
      S.indicator f y - T.indicator f y := by
    by_cases hys : y ∈ S <;> by_cases hyt : y ∈ T
    · simp [Set.symmDiff_def, hys, hyt]
    · have hgt : t < coordSum y := lt_of_not_ge (fun h => hyt ⟨hsub hys,h⟩)
      simp [Set.symmDiff_def, hys, hyt, abs_of_nonneg (sub_nonneg.mpr hgt.le), f]
    · have hle : coordSum y ≤ t := hyt.2
      simp [Set.symmDiff_def, hys, hyt, abs_of_nonpos (sub_nonpos.mpr hle), f]
    · simp [Set.symmDiff_def, hys, hyt]
  have hd : ch6MarginalProfitExcess a S = (∫ y in S, f y ∂μ) - ∫ y in T, f y ∂μ := by
    change (∫ y in symmDiff S T, |f y| ∂μ) = _
    rw [← integral_indicator hD, ← integral_indicator hS, ← integral_indicator hT,
      ← integral_sub ((integrable_indicator_iff hS).2 (hi.mono_set hsub))
        ((integrable_indicator_iff hT).2 (hi.mono_set hTS))]
    exact integral_congr_ae (Filter.Eventually.of_forall he)
  have hsplit (A : Set (ℝ × ℝ)) (hA : A ⊆ unitClosedSquare) :
      (∫ y in A, f y ∂μ) = (∫ y in A, coordSum y ∂μ) - t*(μ A).toReal := by
    change IntegrableOn coordSum unitClosedSquare μ at hcoord
    rw [show f = (fun y => coordSum y - t) from rfl,
      integral_sub (hcoord.mono_set hA) (integrable_const _), setIntegral_const]
    simp only [Measure.real, smul_eq_mul, mul_comm]
  refine ⟨?_, integral_nonneg fun _ => abs_nonneg _⟩
  rw [hd, hsplit S hsub, hsplit T hTS, hm, hmass, hmoment]
  change 2*a + _ - (2*a+a*t^2+t^3) = _
  ring

private theorem regularClosedSubsetOfNullDiff {A B : Set (ℝ × ℝ)}
    (hA : closure (interior A) = A) (hB : IsClosed B) (hAQ : A ⊆ unitClosedSquare)
    (hnull : volume ((A \ B) ∩ unitOpenSquare) = 0) : A ⊆ B := by
  have hInt : interior A ⊆ B := by
    intro y hy
    by_contra hyn
    have ho : IsOpen (interior A \ B) := isOpen_interior.sdiff hB
    have hn : (interior A \ B).Nonempty := ⟨y, hy, hyn⟩
    have hsub : interior A \ B ⊆ (A \ B) ∩ unitOpenSquare := by
      intro z hz
      refine ⟨⟨interior_subset hz.1, hz.2⟩, ?_⟩
      have hzq := interior_mono hAQ hz.1
      simpa only [unitClosedSquare, unitOpenSquare, interior_prod_eq, interior_Icc] using hzq
    exact (ho.measure_pos volume hn).ne' (measure_mono_null hsub hnull)
  rw [← hA]
  exact closure_minimal hInt hB

private theorem zeroExcessImpliesTriangle (M : Ch2OriginalModel) {a : ℝ} (ha : 0 < a)
    (hex : ch6MarginalProfitExcess a (unitZeroSet (M.v a)) = 0) :
    unitZeroSet (M.v a) = swTriangle (exclCutoff a) := by
  let Z := unitZeroSet (M.v a)
  let t := exclCutoff a
  let T := swTriangle t
  let B := symmDiff Z T
  let μ := ch6Mu a
  obtain ⟨hZcv, hZcl, _, hZint, _⟩ := zeroSetGeometry M ha
  have hTcl : IsClosed T := triangleClosed t
  have hB : MeasurableSet B := hZcl.measurableSet.symmDiff hTcl.measurableSet
  have hZq : Z ⊆ unitClosedSquare := fun _ hy => hy.1
  have hTq : T ⊆ unitClosedSquare := fun _ hy => hy.1
  have hi : IntegrableOn (fun y => |coordSum y-t|) B μ := by
    apply (sumContinuous.sub continuous_const).abs.continuousOn.integrableOn_compact
      (μ := μ) closedSquareCompact |>.mono_set
    change symmDiff Z T ⊆ unitClosedSquare
    rw [Set.symmDiff_def]
    exact Set.union_subset (Set.sdiff_subset.trans hZq) (Set.sdiff_subset.trans hTq)
  have hz := (integral_eq_zero_iff_of_nonneg (fun _ => abs_nonneg _) hi).mp hex
  have hn : ∀ᵐ y ∂μ.restrict B, coordSum y ≠ t := ae_restrict_of_ae
    (ae_iff.mpr (by simpa only [not_not] using muLevelNull a t ha.le))
  have he : ∀ᵐ y ∂μ.restrict B, False := by
    filter_upwards [hz,hn] with y hy hneq
    exact hneq (sub_eq_zero.mp (abs_eq_zero.mp hy))
  have hμB : μ B = 0 := by
    have h0 := ae_iff.mp he
    simpa only [not_false_eq_true, Set.ofPred_true, Measure.restrict_apply_univ] using h0
  have hvol : volume (B ∩ unitOpenSquare) = 0 := by
    have hle : ENNReal.ofReal 3 * volume (B ∩ unitOpenSquare) ≤ μ B := by
      rw [muApply a hB]
      exact (le_self_add (a := ENNReal.ofReal 3 * volume (B ∩ unitOpenSquare)) (b := _)).trans le_self_add
    rw [hμB, nonpos_iff_eq_zero, mul_eq_zero] at hle
    exact hle.resolve_left (by norm_num)
  have hZint' : (interior Z).Nonempty := by
    by_contra! h
    change 0 < volume (interior Z) at hZint
    rw [h, measure_empty] at hZint
    exact (lt_irrefl 0) hZint
  have hTcv : Convex ℝ T :=
    ((convex_Icc _ _).prod (convex_Icc _ _)).inter
      ((convex_Iic t).linear_preimage (LinearMap.fst ℝ ℝ ℝ + LinearMap.snd ℝ ℝ ℝ))
  have ht0 : 0 < t := (exclCutoff_spec_and_kappa_inv ha.le).1
  have ht1 : t < 1 := cutoffLtOne ha.le
  have hTin : swOpenTriangle t ⊆ interior T := interior_maximal
    (fun _ hy => ⟨openSquareSubset hy.1, hy.2.le⟩)
    (openSquareOpen.inter (isOpen_lt sumContinuous continuous_const))
  have hTne : (interior T).Nonempty := by
    refine ⟨(t/4,t/4), hTin ⟨⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩, ?_⟩⟩
    change t/4+t/4 < t
    linarith
  have hZreg := (hZcv.closure_interior_eq_closure_of_nonempty_interior hZint').trans hZcl.closure_eq
  have hTreg := (hTcv.closure_interior_eq_closure_of_nonempty_interior hTne).trans hTcl.closure_eq
  change volume (symmDiff Z T ∩ unitOpenSquare) = 0 at hvol
  rw [Set.symmDiff_def] at hvol
  exact (regularClosedSubsetOfNullDiff hZreg hTcl hZq (measure_mono_null
    (Set.inter_subset_inter Set.subset_union_left Set.Subset.rfl) hvol)).antisymm
      (regularClosedSubsetOfNullDiff hTreg hZcl hTq (measure_mono_null
        (Set.inter_subset_inter Set.subset_union_right Set.Subset.rfl) hvol))

private theorem gradientComponents (M : Ch2OriginalModel) {a : ℝ} (ha : 0 < a) :
    IntegrableOn (fun y => (grad2D (M.v a) y).1) unitOpenSquare volume ∧
    IntegrableOn (fun y => (grad2D (M.v a) y).2) unitOpenSquare volume := by
  let Q := unitOpenSquare
  let v := M.v a
  let _ : IsFiniteMeasure (volume.restrict Q) := ⟨by rw [Measure.restrict_apply_univ]; simp [Q,squareVolume]⟩
  have hcv : Convex ℝ unitClosedSquare := (convex_Icc _ _).prod (convex_Icc _ _)
  have htest (l : (ℝ × ℝ) →L[ℝ] ℝ) (hl : IsLipschitzOnSquare l) :
      IntegrableOn (rcFirstVarIntegrand a v l) Q volume :=
    (M.hRCIntegrable Q Set.Subset.rfl openSquareOpen.measurableSet a ha.le v l
      (M.hConv a ha) (M.hCont a ha) (M.hLip a ha)
      (l.toLinearMap.convexOn hcv) l.continuous.continuousOn hl).2.2.1
  constructor
  · let l := ContinuousLinearMap.fst ℝ ℝ ℝ
    have hl : IsLipschitzOnSquare l := ⟨1, zero_le_one, by
      intro x _ y _
      change |x.1-y.1| ≤ 1*(|x.1-y.1|+|x.2-y.2|)
      linarith [abs_nonneg (x.2-y.2)]⟩
    apply ((htest l hl).add (integrable_const a)).congr
    exact Filter.Eventually.of_forall fun y => by
      change rcFirstVarIntegrand a v l y + a = (grad2D v y).1
      unfold rcFirstVarIntegrand
      simp only [show grad2D (⇑l) y = (1,0) by unfold grad2D; rw [l.fderiv]; rfl,
        mul_one, mul_zero, add_zero]
      change (grad2D v y).1 - (a+y.1) + y.1 + a = _
      ring
  · let l := ContinuousLinearMap.snd ℝ ℝ ℝ
    have hl : IsLipschitzOnSquare l := ⟨1, zero_le_one, by
      intro x _ y _
      change |x.2-y.2| ≤ 1*(|x.1-y.1|+|x.2-y.2|)
      linarith [abs_nonneg (x.1-y.1)]⟩
    apply ((htest l hl).add (integrable_const a)).congr
    exact Filter.Eventually.of_forall fun y => by
      change rcFirstVarIntegrand a v l y + a = (grad2D v y).2
      unfold rcFirstVarIntegrand
      simp only [show grad2D (⇑l) y = (0,1) by unfold grad2D; rw [l.fderiv]; rfl,
        mul_one, mul_zero, zero_add]
      change (grad2D v y).2 - (a+y.2) + y.2 + a = _
      ring

/-- 4. Ch. 6 §6.2 Eq. (1): Exact `μ_a`-integrals `μ_a(T_{t_a}) = 1` and `∫_{T_{t_a}} s dμ_a = t_a^3 + a t_a^2`,
nullity of level sets `{s = t_a}`, symmetric-difference excess identity `2a + ∫_S s dμ_a - (2a + a t_a^2 + t_a^3) =
∫_{S △ T_{t_a}} |s - t_a| dμ_a`, derivation of Eq. (7) & Eq. (1) from MRZ Eqs. (4)–(6) (`Ch6FirstMomentIdentity M a`),
and equality characterization `excess = 0 ↔ Z_a = T_{t_a}`. -/
theorem ch6_triangle_mu_integrals_and_exact_marginal_profit_identity
    (M : Ch2OriginalModel) {a : ℝ} (ha : 0 < a) :
    let t := exclCutoff a
    let T := swTriangle t
    let Z := unitZeroSet (M.v a)
    (ch6Mu a T).toReal = 1 ∧
    (∫ y in T, coordSum y ∂(ch6Mu a)) = t ^ 3 + a * t ^ 2 ∧
    (∀ r : ℝ, ch6Mu a {y : ℝ × ℝ | coordSum y = r} = 0) ∧
    (∀ S : Set (ℝ × ℝ), MeasurableSet S → S ⊆ unitClosedSquare → (ch6Mu a S).toReal = 1 →
      2 * a + (∫ y in S, coordSum y ∂(ch6Mu a)) - ch6MarginalProfitLowerBound a =
        ch6MarginalProfitExcess a S ∧
      0 ≤ ch6MarginalProfitExcess a S) ∧
    (Ch6FirstMomentIdentity M a →
      (∫ y in unitOpenSquare, ((grad2D (M.v a) y).1 + (grad2D (M.v a) y).2) ∂volume) =
        2 * a + ∫ y in Z, coordSum y ∂(ch6Mu a) ∧
      deriv (fun b => rcProfit b (M.v b)) a - ch6MarginalProfitLowerBound a =
        ch6MarginalProfitExcess a Z ∧
      0 ≤ ch6MarginalProfitExcess a Z ∧
      (ch6MarginalProfitExcess a Z = 0 ↔ Z = T)) := by
  dsimp only
  obtain ⟨hm, hmoment⟩ := triangleMassMoment ha.le
  refine ⟨hm, hmoment, fun r => muLevelNull a r ha.le, fun _ => excessSpend ha.le, ?_⟩
  intro h
  let Z := unitZeroSet (M.v a)
  obtain ⟨_, hZcl, _, _, _⟩ := zeroSetGeometry M ha
  have hsub : Z ⊆ unitClosedSquare := fun _ hy => hy.1
  obtain ⟨hex, hex₀⟩ := excessSpend ha.le hZcl.measurableSet hsub h.hZeroMuMassOne
  obtain ⟨z, hz₁, hz₂, hv₁, hv₂⟩ := h.hZeroBarycenterEqGlobalMoment
  obtain ⟨hi₁, hi₂⟩ := gradientComponents M ha
  have hzcoord : (∫ y in Z, coordSum y ∂(ch6Mu a)) =
      (∫ y in Z, y.1 ∂(ch6Mu a)) + ∫ y in Z, y.2 ∂(ch6Mu a) := by
    exact integral_add
      ((continuous_fst.continuousOn.integrableOn_compact closedSquareCompact).mono_set hsub)
      ((continuous_snd.continuousOn.integrableOn_compact closedSquareCompact).mono_set hsub)
  have hgrad : (∫ y in unitOpenSquare, ((grad2D (M.v a) y).1 + (grad2D (M.v a) y).2)) =
      2*a + ∫ y in Z, coordSum y ∂(ch6Mu a) := by
    rw [integral_add hi₁ hi₂, hzcoord, ← hz₁, ← hz₂, hv₁, hv₂]
    ring
  have hder := ((ch6_l2_grad_lipschitz_and_profit_envelope_deriv M).2.2 ha).deriv
  refine ⟨hgrad, ?_, hex₀, ⟨zeroExcessImpliesTriangle M ha, ?_⟩⟩
  swap
  · intro hEq
    rw [hEq]
    simp [ch6MarginalProfitExcess]
  rw [hder, hgrad]
  exact hex

private theorem tentIntegral (t : ℝ) {L : ℝ} (hL : 0 ≤ L) :
    Integrable (fun r : ℝ => max (L-|r-t|) 0) volume ∧
      (∫ r : ℝ, max (L-|r-t|) 0) = L^2 := by
  let f : ℝ → ℝ := fun r => max (L-|r-t|) 0
  let I := Set.Ioc (t-L) (t+L)
  have hc : Continuous f := by unfold f; fun_prop
  have hi : IntegrableOn f I := hc.integrableOn_Icc.mono_set Set.Ioc_subset_Icc_self
  have hf : I.indicator f = f := by
    funext r
    by_cases hr : r ∈ I
    · exact Set.indicator_of_mem hr _
    · rw [Set.indicator_of_notMem hr]
      change 0 = max (L-|r-t|) 0
      have h : L ≤ |r-t| := by
        by_contra! h
        exact hr ⟨by linarith [(abs_lt.mp h).1], by linarith [(abs_lt.mp h).2]⟩
      exact (max_eq_right (sub_nonpos.mpr h)).symm
  change Integrable f volume ∧ (∫ r, f r) = _
  refine ⟨hf ▸ (integrable_indicator_iff measurableSet_Ioc).mpr hi, ?_⟩
  rw [← hf, integral_indicator measurableSet_Ioc, ← intervalIntegral.integral_of_le (by linarith)]
  have hlt : t-L ≤ t := by linarith
  have hrt : t ≤ t+L := by linarith
  rw [← intervalIntegral.integral_add_adjacent_intervals
    (hc.intervalIntegrable (t-L) t) (hc.intervalIntegrable t (t+L))]
  have left : (∫ r in (t-L)..t, f r) = (∫ r in (t-L)..t, r-(t-L)) := by
    apply intervalIntegral.integral_congr
    intro r hr
    rw [Set.uIcc_of_le hlt] at hr
    change max (L-|r-t|) 0 = _
    rw [abs_of_nonpos (sub_nonpos.mpr hr.2), max_eq_left (by linarith [hr.1])]
    ring
  have right : (∫ r in t..(t+L), f r) = (∫ r in t..(t+L), (t+L)-r) := by
    apply intervalIntegral.integral_congr
    intro r hr
    rw [Set.uIcc_of_le hrt] at hr
    change max (L-|r-t|) 0 = _
    rw [abs_of_nonneg (sub_nonneg.mpr hr.1), max_eq_left (by linarith [hr.2])]
    ring
  rw [left, right, intervalIntegral.integral_sub (f := fun r : ℝ => r) (g := fun _ => t-L)
    (continuous_id.intervalIntegrable _ _) (continuous_const.intervalIntegrable _ _),
    intervalIntegral.integral_sub (f := fun _ => t+L) (g := fun r : ℝ => r)
    (continuous_const.intervalIntegrable _ _) (continuous_id.intervalIntegrable _ _),
    integral_id, integral_id]
  simp only [intervalIntegral.integral_const, smul_eq_mul]
  ring

/-- 5. Ch. 6 §6.2 p. 22 quantitative stability: `ch6Mu a` pushforward strip mass is bounded by `M_a = 3 + 2a`,
and layer-cake integration yields `m^2 / (4(3 + 2a)) ≤ ∫_{Z △ T_{t_a}} |s - t_a| dμ_a` (`m = μ_a(Z △ T_{t_a})`). -/
theorem ch6_quantitative_marginal_profit_stability
    (M : Ch2OriginalModel) {a : ℝ} (ha : 0 < a) :
    let t := exclCutoff a
    let T := swTriangle t
    (∀ h : ℝ, 0 ≤ h →
      ch6Mu a {y : ℝ × ℝ | y ∈ unitClosedSquare ∧ t ≤ coordSum y ∧ coordSum y < t + h} ≤
        ENNReal.ofReal ((3 + 2 * a) * h) ∧
      ch6Mu a {y : ℝ × ℝ | y ∈ unitClosedSquare ∧ t - h < coordSum y ∧ coordSum y ≤ t} ≤
        ENNReal.ofReal ((3 + 2 * a) * h)) ∧
    (∀ Z : Set (ℝ × ℝ), MeasurableSet Z → Z ⊆ unitClosedSquare → (ch6Mu a Z).toReal = 1 →
      let m := (ch6Mu a (symmDiff Z T)).toReal
      m ^ 2 / (4 * (3 + 2 * a)) ≤ ch6MarginalProfitExcess a Z) ∧
    (Ch6FirstMomentIdentity M a →
      let m := (ch6Mu a (symmDiff (unitZeroSet (M.v a)) T)).toReal
      m ^ 2 / (4 * (3 + 2 * a)) ≤
        deriv (fun b => rcProfit b (M.v b)) a - ch6MarginalProfitLowerBound a) := by
  dsimp only
  let t := exclCutoff a
  let T := swTriangle t
  let μ := ch6Mu a
  let K := 3+2*a
  have hK : 0 < K := by dsimp [K]; positivity
  have hpush : Measure.map coordSum μ ≤ ENNReal.ofReal K • (volume : Measure ℝ) := muSumMapLe ha.le
  have hstrip {I : Set ℝ} (hi : MeasurableSet I) :
      μ (unitClosedSquare ∩ coordSum ⁻¹' I) ≤ ENNReal.ofReal K * volume I := by
    calc
      _ ≤ μ (coordSum ⁻¹' I) := measure_mono Set.inter_subset_right
      _ = (Measure.map coordSum μ) I := (Measure.map_apply sumContinuous.measurable hi).symm
      _ ≤ _ := Measure.le_iff'.mp hpush I
  have hstable (Z : Set (ℝ × ℝ)) (_ : MeasurableSet Z) (hZQ : Z ⊆ unitClosedSquare) :
      (μ (symmDiff Z T)).toReal ^ 2 / (4*K) ≤ ch6MarginalProfitExcess a Z := by
    let D := symmDiff Z T
    let m := (μ D).toReal
    let L := m/(2*K)
    let f : ℝ → ℝ := fun r => max (L-|r-t|) 0
    have hL : 0 ≤ L := div_nonneg ENNReal.toReal_nonneg (by positivity)
    have hfc : Continuous f := by unfold f; fun_prop
    have hfi : Integrable f (ENNReal.ofReal K • (volume : Measure ℝ)) :=
      (tentIntegral t hL).1.smul_measure ENNReal.ofReal_ne_top
    have hbound : (∫ y in D, f (coordSum y) ∂μ) ≤ K*L^2 := by
      rw [← integral_map sumContinuous.measurable.aemeasurable hfc.aestronglyMeasurable]
      have h := integral_mono_measure
        ((Measure.map_mono Measure.restrict_le_self sumContinuous.measurable).trans hpush :
          Measure.map coordSum (μ.restrict D) ≤ ENNReal.ofReal K • (volume : Measure ℝ))
        (Filter.Eventually.of_forall fun r => le_max_right (L-|r-t|) 0) hfi
      rw [integral_smul_measure, ENNReal.toReal_ofReal hK.le, smul_eq_mul, (tentIntegral t hL).2] at h
      exact h
    have hDq : D ⊆ unitClosedSquare := by
      change symmDiff Z T ⊆ unitClosedSquare
      rw [Set.symmDiff_def]
      exact Set.union_subset (Set.sdiff_subset.trans hZQ) (fun _ hy => hy.1.1)
    have hgi : IntegrableOn (fun y => |coordSum y-t|) D μ :=
      ((sumContinuous.sub continuous_const).abs.continuousOn.integrableOn_compact
        closedSquareCompact).mono_set hDq
    have hpi : IntegrableOn (fun y => f (coordSum y)) D μ :=
      ((hfc.comp sumContinuous).continuousOn.integrableOn_compact closedSquareCompact).mono_set hDq
    have hin := integral_mono_ae (integrable_const L) (hgi.add hpi)
      (Filter.Eventually.of_forall fun y => by
        change L ≤ |coordSum y-t| + max (L-|coordSum y-t|) 0
        linarith [le_max_left (L-|coordSum y-t|) (0 : ℝ)])
    simp only [Pi.add_apply] at hin
    rw [setIntegral_const, integral_add hgi hpi] at hin
    change m*L ≤ ch6MarginalProfitExcess a Z + (∫ y in D, f (coordSum y) ∂μ) at hin
    have hval : m^2/(4*K) = m*L-K*L^2 := by
      dsimp only [L]
      field_simp
      ring
    change m^2/(4*K) ≤ _
    rw [hval]
    linarith
  refine ⟨?_, fun Z hz hq _ => hstable Z hz hq, ?_⟩
  · intro h hh
    constructor
    · calc
        _ ≤ ENNReal.ofReal K * volume (Set.Ico t (t+h)) := hstrip measurableSet_Ico
        _ = _ := by rw [Real.volume_Ico, add_sub_cancel_left, ENNReal.ofReal_mul hK.le]
    · calc
        _ ≤ ENNReal.ofReal K * volume (Set.Ioc (t-h) t) := hstrip measurableSet_Ioc
        _ = _ := by rw [Real.volume_Ioc, sub_sub_cancel, ENNReal.ofReal_mul hK.le]
  · intro h
    obtain ⟨_, hZcl, _, _, _⟩ := zeroSetGeometry M ha
    rw [((ch6_triangle_mu_integrals_and_exact_marginal_profit_identity M ha).2.2.2.2 h).2.1]
    exact hstable _ hZcl.measurableSet fun _ hy => hy.1

-- Chapter 2 keeps these lemmas private in its legacy modules. Resolve those existing
-- declarations by name so the continuation argument can reuse their proofs in this file.
open Lean in
local elab "chapter2Lemma%" m:ident n:ident : term =>
  return mkConst (mkPrivateNameCore
    (`F06FormalEconLab.Ch2 ++ m.getId) (`F06FormalEconLab.Ch2 ++ n.getId))

private theorem maximalOriginalChord (M : Ch2OriginalModel) :
    HasPaidSWChordAt (M.v 2) (sSup (paidSWChordSums M.v)) := by
  have hclassify (a : ℝ) (ha : 0 < a) (hc : HasPaidTwoEndedChord (M.v a)) :
      ∃ S, HasPaidSWChordAt (M.v a) S := by
    obtain ⟨c, p, hc⟩ := hc
    obtain ⟨S, _, _, _, _, _, _, hS⟩ :=
      (chapter2Lemma% VariationalGrounding original_paid_chord_classification) M ha hc
    exact ⟨S, hS⟩
  have hthreshold := unique_critical_threshold_of_rochet_chone M
  dsimp only at hthreshold
  let N : Ch2VariationalModel :=
    { v := M.v
      hConv := M.hConv
      hCont := M.hCont
      hNoPaid2DFace := M.hNoPaid2DFace
      hClassify := hclassify
      hSWChordSlope := fun _ _ ha hc => by
        obtain ⟨hS, hκ, _⟩ := derived_inner_triangle_uniqueness_of_rochet_chone M ha hc
        exact ⟨hS,hκ⟩
      hInnerEq := fun _ _ ha hc _ =>
        (derived_inner_triangle_uniqueness_of_rochet_chone M ha hc).2.2.2.2.2
      hContinue := fun _ _ _ ha hc _ hkb =>
        (derived_exact_continuation_minimality_of_rochet_chone M ha hc hkb).2.2.2.2.2.2
      hLargeParam := fun a ha => by
        have h : a ∈ paidChordParams M.v := by
          rw [hthreshold.2.2.2.2.1]
          exact hthreshold.2.2.2.1.trans_le ha
        exact h.2
      hSmallBarrier := fun a ha ha₂ hc => by
        obtain ⟨S, hS⟩ := hclassify a ha hc
        obtain ⟨_, hκ, _, _, _, hinner, _⟩ :=
          derived_inner_triangle_uniqueness_of_rochet_chone M ha hS
        have hcut := (chapter2Lemma% VariationalGrounding cutoff_lt_of_kappa_lt)
          ha.le hS.1.1 hκ
        let s := exclCutoff a
        have hs0 := (exclCutoff_spec_and_kappa_inv ha.le).1
        have hsq : (s,0) ∈ unitClosedSquare :=
          ⟨⟨hs0.le, (hcut.trans hS.1.2).le⟩, ⟨le_rfl,zero_le_one⟩⟩
        have hz : M.v a (s,0) = 0 := by
          rw [hinner _ ⟨hsq, by simpa [coordSum,s] using hcut.le⟩]
          simp [coordSum,s,innerProfile]
        have hle := ((derived_small_barrier_and_ne_slope_of_rochet_chone M).1 a ha ha₂).2.2
          (s,0) hsq
        have hB := (smallBarrierH_convex_deriv_and_flux ha.le ha₂.le).2.2.2.2.2.2.2.2.2
        change smallBarrierH a (s,0) = lowerBarrierB a at hB
        rwa [hB,hz] at hle }
  exact maximal_chord_attained_above_threshold N hthreshold.2.2.2.1

private theorem continuationZeroSet (M : Ch2OriginalModel) {a b S : ℝ} (ha : 0 < a)
    (hChord : HasPaidSWChordAt (M.v a) S) (hb : 0 ≤ b) (hkb : kappa S ≤ b) :
    unitZeroSet (M.v b) = swTriangle (exclCutoff b) := by
  have he := (derived_exact_continuation_minimality_of_rochet_chone M ha hChord hkb).2.2.2.2.2.2
  have ht := (chapter2Lemma% VariationalGrounding cutoff_le_of_kappa_le) hb hChord.1.1 hkb
  obtain ⟨_, hka, _, _, _, _, hstrict⟩ :=
    derived_inner_triangle_uniqueness_of_rochet_chone M ha hChord
  have hta := (chapter2Lemma% VariationalGrounding cutoff_le_of_kappa_le) ha.le hChord.1.1 hka.le
  have hp := (chapter2Lemma% VariationalGrounding profile_slope_at_cut) ha.le hta
  obtain ⟨_, _, hn, hpos, _⟩ := innerProfile_hasDerivAt_and_convex hb
  ext y
  change (y ∈ unitClosedSquare ∧ M.v b y = 0) ↔
    (y ∈ unitClosedSquare ∧ coordSum y ≤ exclCutoff b)
  apply and_congr_right
  intro hy
  rw [he y hy]
  by_cases hs : coordSum y ≤ S
  · rw [continuationProfile, ite_eq_left hs]
    exact ⟨fun h => le_of_not_gt (fun hlt => (hpos _ hlt).2.ne' h),
      fun h => ite_eq_left h⟩
  · have hgt := lt_of_not_ge hs
    rw [continuationProfile, ite_eq_right hs]
    have h := hstrict y hy hgt
    rw [hp] at h
    have hmul := mul_nonneg (sub_nonneg.mpr hkb) (sub_nonneg.mpr hgt.le)
    have hV : 0 < M.v a y + (b-a)*(coordSum y-S)+innerProfile b S-innerProfile a S := by
      nlinarith only [h, hmul, hn S]
    exact ⟨fun hz => (hV.ne' hz).elim, fun hcut => (hs (hcut.trans ht)).elim⟩

private theorem innerVariationCongr {b S : ℝ} {v u : ℝ × ℝ → ℝ}
    (hb : 0 ≤ b) (hcut : exclCutoff b ≤ S) (hS : S < 1)
    (he : ∀ y ∈ swTriangle S, v y = u y) :
    innerFirstVariation b S v = innerFirstVariation b S u := by
  have ht := (exclCutoff_spec_and_kappa_inv hb).1.le
  have haxis (x : ℝ) (hx : x ∈ Set.Icc 0 S) :
      v (x,0) = u (x,0) ∧ v (0,x) = u (0,x) :=
    ⟨he _ ⟨⟨⟨hx.1, hx.2.trans hS.le⟩, ⟨le_rfl,zero_le_one⟩⟩,
        by simpa [coordSum] using hx.2⟩,
      he _ ⟨⟨⟨le_rfl,zero_le_one⟩, ⟨hx.1,hx.2.trans hS.le⟩⟩,
        by simpa [coordSum] using hx.2⟩⟩
  have harea : (∫ y in swTriangle (exclCutoff b), v y) =
      ∫ y in swTriangle (exclCutoff b), u y :=
    setIntegral_congr_fun (triangleClosed _).measurableSet (fun y hy =>
      he y ⟨hy.1,hy.2.trans hcut⟩)
  have haxes : (∫ x in (0 : ℝ)..exclCutoff b, v (x,0) + v (0,x)) =
      (∫ x in (0 : ℝ)..exclCutoff b, u (x,0) + u (0,x)) := by
    apply intervalIntegral.integral_congr
    intro x hx
    rw [Set.uIcc_of_le ht] at hx
    obtain ⟨h₁,h₂⟩ := haxis x ⟨hx.1,hx.2.trans hcut⟩
    exact congrArg₂ (· + ·) h₁ h₂
  unfold innerFirstVariation
  rw [harea,haxes]
  congr 1
  apply intervalIntegral.integral_congr
  intro s hs
  rw [Set.uIcc_of_le hcut] at hs
  have hs₀ := ht.trans hs.1
  obtain ⟨h₁,h₂⟩ := haxis s ⟨hs₀,hs.2⟩
  have hchord : (∫ x in (0 : ℝ)..s, v (x,s-x)) = (∫ x in (0 : ℝ)..s, u (x,s-x)) := by
    apply intervalIntegral.integral_congr
    intro x hx
    rw [Set.uIcc_of_le hs₀] at hx
    exact he _ ⟨⟨⟨hx.1,hx.2.trans (hs.2.trans hS.le)⟩,
      ⟨by linarith [hx.2], by linarith [hx.1,hs.2,hS]⟩⟩, by simpa [coordSum] using hs.2⟩
  dsimp only
  rw [h₁,h₂,hchord]

private theorem zeroCutContinuation (M : Ch2OriginalModel) {a b : ℝ}
    (ha : 0 < a) (hab : a < b)
    (hZ : unitZeroSet (M.v a) = swTriangle (exclCutoff a))
    (hExt : Ch6ZeroCutExteriorLocalization M a) :
    (∀ y ∈ unitClosedSquare, M.v b y = continuationProfile a b (exclCutoff a) (M.v a) y) ∧
      HasPaidSWChordAt (M.v b) (exclCutoff a) := by
  let S := exclCutoff a
  let u := fun y => innerProfile b (coordSum y)
  let V := continuationProfile a b S (M.v a)
  let E := swOpenExterior S
  let T := swOpenTriangle S
  let k := rcCutFlux a S 0
  let L := rcCutFirstVar E a S k (-1) (M.v a)
  let C := innerProfile b S - (b-a)*S
  let ℓ := fun y => C + (b-a)*coordSum y
  let A := ContinuousLinearMap.fst ℝ ℝ ℝ + ContinuousLinearMap.snd ℝ ℝ ℝ
  have hb := ha.trans hab
  have ⟨hS₀,hSmax,_,hk⟩ := exclCutoff_spec_and_kappa_inv ha.le
  have hS₁ : S < 1 := cutoffLtOne ha.le
  have hcut : exclCutoff b < S := (chapter2Lemma% VariationalGrounding cutoff_lt_of_kappa_lt)
    hb.le hS₀ (hk.symm ▸ hab)
  have hp : innerProfileDeriv b S = b-a := by
    rw [(chapter2Lemma% VariationalGrounding profile_slope_at_cut) hb.le hcut.le]
    exact congrArg (b - ·) hk
  obtain ⟨hdu,hcu,hnu,hpu,_⟩ := innerProfile_hasDerivAt_and_convex hb.le
  have hzero (y : ℝ × ℝ) (hy : y ∈ unitClosedSquare) (hs : coordSum y ≤ S) :
      M.v a y = 0 := (hZ.symm ▸ (show y ∈ swTriangle S from ⟨hy,hs⟩)).2
  have hinit : innerProfile a S = 0 := ite_eq_left le_rfl
  have heqL (y : ℝ × ℝ) (hs : coordSum y ≤ S) : V y = u y := ite_eq_left hs
  have heqR (y : ℝ × ℝ) (hy : y ∈ unitClosedSquare) (hs : S ≤ coordSum y) :
      V y = M.v a y + ℓ y := by
    rcases hs.eq_or_lt with he | he
    · rw [heqL y he.ge, hzero y hy he.ge]
      dsimp only [u,ℓ,C]
      rw [← he]
      ring
    · change (if coordSum y ≤ S then _ else _) = _
      rw [ite_eq_right he.not_ge, hinit]
      dsimp only [ℓ,C]
      ring
  have hTan (s : ℝ) (hs : s ≤ S) :
      innerProfile b S + (b-a)*(s-S) ≤ innerProfile b s := by
    rcases hs.eq_or_lt with rfl | hs
    · simp
    · have h := hcu.slope_le_of_hasDerivAt (Set.mem_univ s) (Set.mem_univ S) hs (hdu S)
      rw [slope_def_field,hp] at h
      have hh := (div_le_iff₀ (sub_pos.mpr hs)).mp h
      linarith only [hh]
  have hℓcv : ConvexOn ℝ unitClosedSquare ℓ :=
    (convexOn_const _ (M.hConv a ha).1).add (((b-a) • A.toLinearMap).convexOn (M.hConv a ha).1)
  have hℓcc : ConcaveOn ℝ unitClosedSquare ℓ :=
    (concaveOn_const _ (M.hConv a ha).1).add (((b-a) • A.toLinearMap).concaveOn (M.hConv a ha).1)
  have hdℓ (y : ℝ × ℝ) : HasFDerivAt ℓ
      ((b-a) • ContinuousLinearMap.fst ℝ ℝ ℝ + (b-a) • ContinuousLinearMap.snd ℝ ℝ ℝ) y := by
    convert ((A.hasFDerivAt (x := y)).const_mul (b-a)).const_add C using 1
    · rfl
    · simp [A, smul_add]
  have htℓ : ContinuousOn ℓ unitClosedSquare :=
    fun y _ => (hdℓ y).continuousAt.continuousWithinAt
  have hlℓ := (chapter2Lemma% VariationalGrounding square_lip_of_fderiv)
    continuousOn_const continuousOn_const (fun y _ => hdℓ y)
  obtain ⟨huc,hut,hul⟩ := (chapter2Lemma% VariationalGrounding inner_profile_regular) hb.le
  let G := fun y => if coordSum y ≤ S then u y - ℓ y else 0
  have hGl (y : ℝ × ℝ) (h : coordSum y ≤ S) : G y = u y - ℓ y := ite_eq_left h
  have hGr (y : ℝ × ℝ) (h : S ≤ coordSum y) : G y = 0 := by
    rcases h.eq_or_lt with he | he
    · rw [hGl _ he.ge]
      dsimp only [u,ℓ,C]
      rw [← he]
      ring
    · exact ite_eq_right he.not_ge
  have hGcv : ConvexOn ℝ unitClosedSquare G := by
    have hGn (y : ℝ × ℝ) (_ : y ∈ unitClosedSquare) : 0 ≤ G y := by
      by_cases hy : coordSum y ≤ S
      · rw [hGl _ hy]
        have h := hTan (coordSum y) hy
        dsimp only [u,ℓ,C]
        linarith only [h]
      · rw [hGr _ (le_of_not_ge hy)]
    have hside {x y : ℝ × ℝ} (hx : x ∈ unitClosedSquare) (hy : y ∈ unitClosedSquare)
        {c d : ℝ} (hc : 0 ≤ c) (hd : 0 ≤ d) (hcd : c+d=1)
        (hxy : coordSum x ≤ S ∧ coordSum y ≤ S ∨ S ≤ coordSum x ∧ S ≤ coordSum y) :
        G (c • x + d • y) ≤ c * G x + d * G y := by
      have hsum := (chapter2Lemma% ThresholdMain coordSum_mix) x y c d
      rcases hxy with ⟨hxs,hys⟩ | ⟨hxs,hys⟩
      · have hz : coordSum (c • x + d • y) ≤ S := by
          rw [hsum]
          simpa only [← add_mul,hcd,one_mul] using
            add_le_add (mul_le_mul_of_nonneg_left hxs hc) (mul_le_mul_of_nonneg_left hys hd)
        rw [hGl _ hz, hGl _ hxs, hGl _ hys]
        exact (huc.sub hℓcc).2 hx hy hc hd hcd
      · have hz : S ≤ coordSum (c • x + d • y) := by
          rw [hsum]
          simpa only [← add_mul,hcd,one_mul] using
            add_le_add (mul_le_mul_of_nonneg_left hxs hc) (mul_le_mul_of_nonneg_left hys hd)
        rw [hGr _ hz,hGr _ hxs,hGr _ hys,mul_zero,mul_zero,add_zero]
    exact ⟨(M.hConv a ha).1, fun x hx y hy c d hc hd hcd =>
      (chapter2Lemma% ThresholdMain convex_across_coordSum) (M.hConv a ha).1 hGn
        (fun y hy => hGr y hy.ge) @hside hx hy hc hd hcd⟩
  have hcV : ConvexOn ℝ unitClosedSquare V := by
    apply (((M.hConv a ha).add hℓcv).add hGcv).congr
    intro y hy
    by_cases hs : coordSum y ≤ S
    · change M.v a y + ℓ y + G y = V y
      rw [hzero y hy hs,hGl _ hs,heqL y hs]
      ring
    · change M.v a y + ℓ y + G y = V y
      rw [hGr _ (le_of_not_ge hs),heqR y hy (le_of_not_ge hs),add_zero]
  have htV : ContinuousOn V unitClosedSquare :=
    continuationProfile_continuousOn hS₀ (M.hCont a ha) fun y hy =>
      (hzero y hy.1 hy.2).trans (ite_eq_left hy.2).symm
  have hlV : IsLipschitzOnSquare V := by
    obtain ⟨c,hc,hv⟩ := M.hLip a ha
    obtain ⟨d,hd,hl⟩ := hlℓ
    apply (chapter2Lemma% VariationalGrounding square_lip_paste) hul _ (fun y _ => heqL y) heqR
    refine ⟨c+d,add_nonneg hc hd,fun x hx y hy => ?_⟩
    rw [show M.v a x + ℓ x - (M.v a y + ℓ y) = (M.v a x-M.v a y)+(ℓ x-ℓ y) by ring,add_mul]
    exact (abs_add_le _ _).trans (add_le_add (hv x hx y hy) (hl x hx y hy))
  have hnV (y : ℝ × ℝ) (hy : y ∈ unitClosedSquare) : 0 ≤ V y := by
    by_cases hs : coordSum y ≤ S
    · rw [heqL y hs]; exact hnu _
    · rw [heqR y hy (le_of_not_ge hs)]
      dsimp only [ℓ,C]
      nlinarith only [M.hNonneg a ha y hy,hnu S,
        mul_nonneg (sub_nonneg.mpr hab.le) (sub_nonneg.mpr (le_of_not_ge hs))]
  have hflux : rcCutFlux b S (innerProfileDeriv b S) = k := by
    rw [hp]
    unfold k rcCutFlux
    congr 1
    ring
  have hT : IsOpen T := openSquareOpen.inter (isOpen_lt sumContinuous continuous_const)
  have hE : IsOpen E := openSquareOpen.inter (isOpen_lt continuous_const sumContinuous)
  have hEs : E ⊆ unitOpenSquare := fun _ hy => hy.1
  have hlocalT (y : ℝ × ℝ) (hy : y ∈ T) : V =ᶠ[nhds y] u := by
    filter_upwards [hT.mem_nhds hy] with z hz
    exact heqL z hz.2.le
  have hlocalE (y : ℝ × ℝ) (hy : y ∈ E) : V =ᶠ[nhds y] (fun z => M.v a z + ℓ z) := by
    filter_upwards [hE.mem_nhds hy] with z hz
    exact heqR z (openSquareSubset hz.1) hz.2.le
  have hgrad : ∀ᵐ y ∂(volume.restrict E),
      grad2D V y = ((grad2D (M.v a) y).1+(b-a), (grad2D (M.v a) y).2+(b-a)) := by
    have hdV := ae_restrict_of_ae_restrict_of_subset hEs
      (M.hRademacher _ (M.hConv a ha) (M.hCont a ha) (M.hLip a ha))
    filter_upwards [hdV,ae_restrict_mem hE.measurableSet] with y hd hy
    rw [grad2D, ((hd.hasFDerivAt.add (hdℓ y)).congr_of_eventuallyEq (hlocalE y hy)).fderiv]
    simp [grad2D]
  have hfirstT (φ : ℝ × ℝ → ℝ) : rcFirstVarOn T b V φ = rcFirstVarOn T b u φ := by
    apply integral_congr_ae
    filter_upwards [ae_restrict_mem hT.measurableSet] with y hy
    simp only [rcFirstVarIntegrand,grad2D,(hlocalT y hy).fderiv_eq]
  have hfirstE (φ : ℝ × ℝ → ℝ) : rcFirstVarOn E b V φ = rcFirstVarOn E a (M.v a) φ := by
    apply integral_congr_ae
    filter_upwards [hgrad] with y hy
    simp [rcFirstVarIntegrand,hy]
    ring
  have hchord (x : ℝ) (hx : x ∈ Set.uIcc 0 S) : (x,S-x) ∈ unitClosedSquare := by
    rw [Set.uIcc_of_le hS₀.le] at hx
    exact ⟨⟨hx.1,hx.2.trans hS₁.le⟩, ⟨by linarith [hx.2],by linarith [hx.1,hS₁]⟩⟩
  have hLV : L V = 0 := by
    have hd : ∀ᵐ y ∂(volume.restrict E),
        rcFirstVarIntegrand a (M.v a) V y =
          rcFirstVarIntegrand a (M.v a) (M.v a) y + rcFirstVarIntegrand a (M.v a) ℓ y := by
      filter_upwards [hgrad,ae_restrict_mem hE.measurableSet] with y hd hy
      rw [rcFirstVarIntegrand,hd,heqR y (openSquareSubset hy.1) hy.2.le]
      simp [rcFirstVarIntegrand,grad2D,(hdℓ y).fderiv]
      ring
    obtain ⟨_,_,hiℓ,hiv,_,_,_⟩ := M.hRCIntegrable E hEs hE.measurableSet a ha.le
      _ ℓ (M.hConv a ha) (M.hCont a ha) (M.hLip a ha) hℓcv htℓ hlℓ
    have he : rcFirstVarOn E a (M.v a) V =
        rcFirstVarOn E a (M.v a) (M.v a) + rcFirstVarOn E a (M.v a) ℓ := by
      unfold rcFirstVarOn
      rw [integral_congr_ae hd,integral_add hiv hiℓ]
    have huv (f : ℝ × ℝ → ℝ) (hf : ContinuousOn f unitClosedSquare) :
        IntervalIntegrable (fun x => f (x,S-x)) volume 0 S :=
      ((hf.comp (by fun_prop) hchord)).intervalIntegrable
    have hc : chordIntegral S V = chordIntegral S (M.v a) + chordIntegral S ℓ := by
      unfold chordIntegral
      rw [intervalIntegral.integral_congr (g := fun x => M.v a (x,S-x) + ℓ (x,S-x))
        (fun x hx => heqR _ (hchord x hx) (by simp [coordSum])),
        intervalIntegral.integral_add (huv _ (M.hCont a ha)) (huv _ htℓ),mul_add]
    have hzv : L (M.v a) = 0 := hExt.hExtSelfZero
    have hzℓ : L ℓ = 0 := hExt.hExtAffineZero C (b-a)
    dsimp [L,rcCutFirstVar] at hzv hzℓ ⊢
    rw [he,hc]
    linarith
  have hf (φ : ℝ × ℝ → ℝ) (hcv : ConvexOn ℝ unitClosedSquare φ)
      (hct : ContinuousOn φ unitClosedSquare) (hl : IsLipschitzOnSquare φ)
      (hi : IntegrableOn (rcFirstVarIntegrand b V φ) unitOpenSquare volume) :
      rcFirstVarOn unitOpenSquare b V φ = innerFirstVariation b S φ + L φ := by
    rw [(chapter2Lemma% VariationalGrounding first_var_partition) hS₀ hS₁ hi,hfirstT,hfirstE]
    have hI := M.hIBP_InnerProfile b S φ hb.le hcut.le hSmax hcv hct hl
    rw [hflux] at hI
    dsimp [L,rcCutFirstVar] at hI ⊢
    linarith
  have hmin (φ : ℝ × ℝ → ℝ) (hcv : ConvexOn ℝ unitClosedSquare φ)
      (hct : ContinuousOn φ unitClosedSquare) (hl : IsLipschitzOnSquare φ)
      (hn : ∀ y ∈ unitClosedSquare, 0 ≤ φ y) : rochetChoneJ b V ≤ rochetChoneJ b φ := by
    have hi := M.hRCIntegrable _ Set.Subset.rfl openSquareOpen.measurableSet
      b hb.le V φ hcV htV hlV hcv hct hl
    obtain ⟨hD,hBr,_⟩ := rcEnergyOn_bregman_identities hi
    change rochetChoneJ b φ - rochetChoneJ b V = _ at hBr
    rw [hf φ hcv hct hl hi.2.2.1, hf V hcV htV hlV hi.2.2.2.1, hLV,
      innerVariationCongr hb.le hcut.le hS₁ (fun _ hy => heqL _ hy.2)] at hBr
    obtain ⟨hi₀,hiz⟩ := innerFirstVariation_nonneg_and_zero_on_profile hb.le hcut.le hSmax
    rw [hiz] at hBr
    linarith [hi₀ hcv hct hn,hExt.hExtNonneg φ hcv hct hl hn]
  have hv := M.hRCMinimizerUnique b hb.le V hcV htV hlV hnV hmin
  refine ⟨hv, ⟨hS₀, hS₁⟩, C, b-a, sub_pos.mpr hab, ?_, ?_, ?_⟩
  · dsimp only [C]
    linarith only [(hpu S hcut).2]
  · intro y hy
    rw [hv y hy]
    change C + (b-a)*y.1+(b-a)*y.2 ≤ V y
    by_cases hs : coordSum y ≤ S
    · rw [heqL y hs]
      have h := hTan (coordSum y) hs
      dsimp only [u,C,coordSum] at h ⊢
      linarith only [h]
    · rw [heqR y hy (le_of_not_ge hs)]
      dsimp only [ℓ,coordSum]
      linarith only [M.hNonneg a ha y hy]
  · ext y
    change (y ∈ unitClosedSquare ∧ M.v b y = C+(b-a)*y.1+(b-a)*y.2) ↔
      (y ∈ unitClosedSquare ∧ coordSum y = S)
    apply and_congr_right
    intro hy
    rw [hv y hy]
    constructor
    · intro h
      by_contra hS
      rcases lt_or_gt_of_ne hS with hs | hs
      · rw [heqL y hs.le] at h
        have hlt := (chapter2Lemma% ThresholdMain innerProfile_strict_tangent) hb.le hcut hs
        rw [hp] at hlt
        dsimp only [u,C,coordSum] at h hlt
        linarith only [h,hlt]
      · rw [heqR y hy hs.le] at h
        have hz : M.v a y = 0 := by dsimp only [ℓ,coordSum] at h; linarith only [h]
        exact hs.not_ge ((hZ ▸ (show y ∈ unitZeroSet (M.v a) from ⟨hy,hz⟩)).2)
    · intro h
      rw [heqL y h.le]
      dsimp only [u,C]
      rw [h]
      change y.1+y.2 = S at h
      linarith only [congrArg ((b-a)* ·) h]

/-- 6. Ch. 6 §6.3 Eqs. (8)–(9): Exact onset characterization on `M : Ch2OriginalModel`:
for `a ≥ a_*`, `M.v a` equals exact continuation of `M.v 2` and `Z_a = T_{t_a}` (`excess = 0`);
conversely, if `Z_a = T_{t_a}` and `Ch6ZeroCutExteriorLocalization M a` holds, every `b > a` satisfies
`M.v b = continuationProfile a b t_a (M.v a)` and realizes a paid SW chord, forcing `a ≥ a_*`.
Combined with `Ch6FirstMomentIdentity M a` and MRZ Eq. (8) localization under `Z_a = T_{t_a}`,
`Π'(a) = ch6MarginalProfitLowerBound a ↔ a ≥ a_*` and strict positivity holds for `0 < a < a_*`. -/
theorem ch6_onset_iff_triangular_zeroSet_and_marginal_profit_excess
    (M : Ch2OriginalModel) :
    let SStar := sSup (paidSWChordSums M.v)
    let aStar := kappa SStar
    (∀ b : ℝ, aStar ≤ b → ∀ y ∈ unitClosedSquare,
      M.v b y = continuationProfile 2 b SStar (M.v 2) y) ∧
    (∀ b : ℝ, aStar ≤ b →
      unitZeroSet (M.v b) = swTriangle (exclCutoff b) ∧
      ch6MarginalProfitExcess b (unitZeroSet (M.v b)) = 0) ∧
    (∀ {a : ℝ}, 0 < a → unitZeroSet (M.v a) = swTriangle (exclCutoff a) →
      Ch6ZeroCutExteriorLocalization M a →
      (∀ b : ℝ, a < b →
        (∀ y ∈ unitClosedSquare,
          M.v b y = continuationProfile a b (exclCutoff a) (M.v a) y) ∧
        HasPaidSWChordAt (M.v b) (exclCutoff a)) ∧
      aStar ≤ a) ∧
    (∀ {a : ℝ}, 0 < a → Ch6FirstMomentIdentity M a →
      (unitZeroSet (M.v a) = swTriangle (exclCutoff a) → Ch6ZeroCutExteriorLocalization M a) →
      (deriv (fun b => rcProfit b (M.v b)) a = ch6MarginalProfitLowerBound a ↔ aStar ≤ a) ∧
      (a < aStar → ch6MarginalProfitLowerBound a < deriv (fun b => rcProfit b (M.v b)) a)) := by
  dsimp only
  let SStar := sSup (paidSWChordSums M.v)
  let aStar := kappa SStar
  have hthreshold := unique_critical_threshold_of_rochet_chone M
  dsimp only at hthreshold
  have hStar : 0 < aStar := by
    have h : (2949/100000 : ℝ) < aStar := hthreshold.2.2.1
    linarith
  have hChord : HasPaidSWChordAt (M.v 2) SStar := maximalOriginalChord M
  have hzero (b : ℝ) (hb : aStar ≤ b) :
      unitZeroSet (M.v b) = swTriangle (exclCutoff b) ∧
        ch6MarginalProfitExcess b (unitZeroSet (M.v b)) = 0 := by
    have he := continuationZeroSet M (by norm_num : (0 : ℝ) < 2) hChord (hStar.le.trans hb) hb
    refine ⟨he, ?_⟩
    rw [he]
    simp [ch6MarginalProfitExcess]
  have hcut {a : ℝ} (ha : 0 < a) (hz : unitZeroSet (M.v a) = swTriangle (exclCutoff a))
      (hExt : Ch6ZeroCutExteriorLocalization M a) : aStar ≤ a := by
    apply le_of_forall_gt_imp_ge_of_dense
    intro b hb
    have hpaid := (zeroCutContinuation M ha hb hz hExt).2
    have hm : b ∈ paidChordParams M.v := ⟨ha.trans hb, paidSWChordAt_implies_paidTwoEndedChord hpaid⟩
    rw [hthreshold.2.2.2.2.1] at hm
    exact hm.le
  refine ⟨?_, hzero, fun ha hz hExt => ⟨fun b hb => zeroCutContinuation M ha hb hz hExt,
    hcut ha hz hExt⟩, ?_⟩
  · intro b hb
    exact (derived_exact_continuation_minimality_of_rochet_chone M
      (by norm_num : (0 : ℝ) < 2) hChord hb).2.2.2.2.2.2
  · intro a ha hm hloc
    have ⟨_, he, hn, hz⟩ :=
      (ch6_triangle_mu_integrals_and_exact_marginal_profit_identity M ha).2.2.2.2 hm
    have hi :
        deriv (fun b => rcProfit b (M.v b)) a = ch6MarginalProfitLowerBound a ↔ aStar ≤ a := by
      constructor
      · intro hd
        have ht := hz.mp (by linarith only [he,hd])
        exact hcut ha ht (hloc ht)
      · intro h
        have ht := (hzero a h).2
        linarith only [he,ht]
    refine ⟨hi, fun hl => lt_of_le_of_ne (sub_nonneg.mp (he.symm ▸ hn)) ?_⟩
    exact fun heq => hl.not_ge (hi.mp heq.symm)

end F06FormalEconLab.Ch6
