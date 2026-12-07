import F06FormalEconLab.Ch6_4.OpenEdgeDefs
import F06FormalEconLab.Ch6_4.Pushforward
import Mathlib.MeasureTheory.Measure.OpenPos

namespace F06FormalEconLab.Ch6_4
open MeasureTheory

/-- Exhaust an open unit interval `(a, a+1)` by countably many compact subintervals. -/
theorem Ioo_eq_iUnion_Icc_inv (a : ℝ) :
    Set.Ioo a (a + 1) =
      ⋃ n : ℕ, Set.Icc (a + 1 / ((n : ℝ) + 2)) (a + 1 - 1 / ((n : ℝ) + 2)) := by
  ext x
  simp only [Set.mem_iUnion]
  constructor
  · intro hx
    obtain ⟨n, hn⟩ := exists_nat_one_div_lt (lt_min (sub_pos.mpr hx.1) (sub_pos.mpr hx.2))
    have hDen : 0 < (n : ℝ) + 1 := by positivity
    have hSmall : 1 / ((n : ℝ) + 2) < min (x - a) (a + 1 - x) :=
      (div_le_div_of_nonneg_left zero_le_one hDen (by linarith)).trans_lt hn
    exact ⟨n, by
      constructor
      · linarith [hSmall.trans_le (min_le_left _ _)]
      · linarith [hSmall.trans_le (min_le_right _ _)]⟩
  · rintro ⟨n, hn⟩
    have hPos : 0 < 1 / ((n : ℝ) + 2) := by positivity
    exact ⟨lt_of_lt_of_le (lt_add_of_pos_right a hPos) hn.1,
      lt_of_le_of_lt hn.2 (sub_lt_self _ hPos)⟩

/-- Under `ContinuousOn F (closedSquare a)`, the image of each open edge is `F_σ` hence Borel measurable. -/
theorem measurableSet_image_openEdge
    {a : ℝ} {F : ℝ × ℝ → ℝ × ℝ}
    (hCont : ContinuousOn F (closedSquare a))
    (e : SquareEdge) :
    MeasurableSet (F '' openEdge a e) := by
  let f : ℝ → ℝ × ℝ := match e with
    | .west => fun t => (a, t)
    | .south => fun t => (t, a)
    | .east => fun t => (a + 1, t)
    | .north => fun t => (t, a + 1)
  have hf : Continuous f := by
    cases e <;>
      first
      | exact continuous_const.prodMk continuous_id
      | exact continuous_id.prodMk continuous_const
  have hImage : f '' Set.Ioo a (a + 1) = openEdge a e := by
    cases e <;> ext ⟨x, y⟩ <;>
      simp only [f, openEdge, Set.mem_image, Set.mem_ofPred_eq, Prod.mk.injEq] <;>
      constructor
    all_goals first
      | rintro ⟨t, ht, rfl, rfl⟩
        exact ⟨rfl, ht⟩
      | rintro ⟨rfl, ht⟩
        first | exact ⟨y, ht, rfl, rfl⟩ | exact ⟨x, ht, rfl, rfl⟩
  have hUpper : a <= a + 1 := le_add_of_nonneg_right zero_le_one
  have hMaps : Set.MapsTo f (Set.Ioo a (a + 1)) (closedSquare a) := by
    intro t ht
    have ht' := Set.Ioo_subset_Icc_self ht
    cases e
    · exact ⟨⟨le_rfl, hUpper⟩, ht'⟩
    · exact ⟨ht', ⟨le_rfl, hUpper⟩⟩
    · exact ⟨⟨hUpper, le_rfl⟩, ht'⟩
    · exact ⟨ht', ⟨hUpper, le_rfl⟩⟩
  rw [← hImage, Set.image_image, Ioo_eq_iUnion_Icc_inv, Set.image_iUnion]
  apply MeasurableSet.iUnion
  intro n
  have hSubset :
      Set.Icc (a + 1 / ((n : ℝ) + 2)) (a + 1 - 1 / ((n : ℝ) + 2)) ⊆
        Set.Ioo a (a + 1) := by
    rw [Ioo_eq_iUnion_Icc_inv]
    exact fun _ ht => Set.mem_iUnion.mpr ⟨n, ht⟩
  exact (isCompact_Icc.image_of_continuousOn
    (hCont.comp hf.continuousOn (hMaps.mono_left hSubset))).isClosed.measurableSet

/-- The piecewise single-edge factor `singleEdgeFluxFactor a F` is Borel measurable. -/
theorem measurable_singleEdgeFluxFactor
    {a : ℝ} {F : ℝ × ℝ → ℝ × ℝ}
    (hCont : ContinuousOn F (closedSquare a)) :
    Measurable (singleEdgeFluxFactor a F) := by
  classical
  have hPaidImage (e : SquareEdge) : MeasurableSet (paidEdgeImage a F e) :=
    (measurableSet_image_openEdge hCont e).inter
      (measurableSet_singleton ((0, 0) : ℝ × ℝ)).compl
  unfold singleEdgeFluxFactor
  exact Measurable.ite (hPaidImage .west) (measurable_const.sub measurable_fst)
    (Measurable.ite (hPaidImage .south) (measurable_const.sub measurable_snd)
      (Measurable.ite (hPaidImage .east) (measurable_fst.sub measurable_const)
        (Measurable.ite (hPaidImage .north) (measurable_snd.sub measurable_const)
          measurable_const)))

/-- When no paid fiber hits two distinct open edges, `singleEdgeFluxFactor` recovers `edgeFluxDensity` on paid open edges. -/
theorem singleEdgeFluxFactor_eq_on_paidOpenEdge
    {a : ℝ} {F : ℝ × ℝ → ℝ × ℝ}
    (hNoTwo : NoPaidTwoEdgeOverlap a F)
    (e : SquareEdge) {x : ℝ × ℝ}
    (hx : x ∈ openEdge a e) (hPaid : F x ≠ (0, 0)) :
    singleEdgeFluxFactor a F (F x) = edgeFluxDensity a e F x := by
  have hThis : F x ∈ paidEdgeImage a F e := ⟨⟨x, hx, rfl⟩, hPaid⟩
  have hOther (e' : SquareEdge) (hne : e ≠ e') : F x ∉ paidEdgeImage a F e' :=
    fun hx' => Set.disjoint_left.mp (hNoTwo e e' hne) hThis hx'
  cases e <;> simp [singleEdgeFluxFactor, edgeFluxDensity, hThis, hOther]

/-- Ch. 6.4 Lemma 6.4.5 square pushforward closure: zero pushforward + no two-edge overlap forces `b =ᵐ[μ] 0`. -/
theorem boundaryFlux_ae_zero_of_noTwoEdgeOverlap
    {a : ℝ} (μ : Measure (ℝ × ℝ)) [IsFiniteMeasure μ]
    (F : ℝ × ℝ → ℝ × ℝ) (b : ℝ × ℝ → ℝ)
    (hCont : ContinuousOn F (closedSquare a))
    (hF : Measurable F)
    (hNoTwo : NoPaidTwoEdgeOverlap a F)
    (hPaidBoundary : ∀ᵐ x ∂μ,
      ∃ e : SquareEdge, x ∈ openEdge a e ∧ F x ≠ (0, 0) ∧ b x = edgeFluxDensity a e F x)
    (hIntegrableG : Integrable (singleEdgeFluxFactor a F) (Measure.map F μ))
    (hPush : ∀ s, MeasurableSet s → ∫ x in F ⁻¹' s, b x ∂μ = 0) :
    b =ᵐ[μ] 0 := by
  refine zeroPushforward_of_fiberConstantDensity μ F b (singleEdgeFluxFactor a F)
    hF (measurable_singleEdgeFluxFactor hCont) ?_ hIntegrableG hPush
  filter_upwards [hPaidBoundary] with x hx
  obtain ⟨e, hEdge, hPaid, hb⟩ := hx
  exact hb.trans (singleEdgeFluxFactor_eq_on_paidOpenEdge hNoTwo e hEdge hPaid).symm

/-- Ch. 6.4 Lemma 6.4.6 boundary-gradient contradiction: west-edge jump across `c ∈ (0, 1)` contradicts `0 < a`. -/
theorem westEdge_contradiction_of_ae_zeroFlux
    {a c : ℝ} {F : ℝ × ℝ → ℝ × ℝ}
    (ha : 0 < a) (hc0 : 0 < c) (hc1 : c < 1)
    (hCont : ContinuousOn F (closedSquare a))
    (hZeroBelow : ∀ s ∈ Set.Ioo 0 c, (F (a, a + s)).1 = 0)
    (hFluxAbove : ∀ᵐ s ∂(volume.restrict (Set.Ioo c 1)), a - (F (a, a + s)).1 = 0) :
    False := by
  let g : ℝ → ℝ := fun s => (F (a, a + s)).1
  have hg : ContinuousOn g (Set.Icc 0 1) := by
    apply continuous_fst.comp_continuousOn
    exact hCont.comp
      (continuous_const.prodMk (continuous_const.add continuous_id)).continuousOn
      (fun _ hs => ⟨⟨le_rfl, le_add_of_nonneg_right zero_le_one⟩,
        le_add_of_nonneg_right hs.1, add_le_add_right hs.2 a⟩)
  have atEndpoint {u v : ℝ} (huv : u < v) (hInterval : Set.Icc u v ⊆ Set.Icc 0 1)
      {k : ℝ} (hEq : g =ᵐ[volume.restrict (Set.Ioo u v)] fun _ => k) :
      Set.EqOn g (fun _ => k) (Set.Icc u v) := by
    rw [restrict_Ioo_eq_restrict_Icc] at hEq
    exact Measure.eqOn_Icc_of_ae_eq volume huv.ne hEq (hg.mono hInterval) continuousOn_const
  have hBelow : g c = 0 :=
    atEndpoint hc0 (Set.Icc_subset_Icc le_rfl hc1.le)
      ((ae_restrict_iff' measurableSet_Ioo).mpr (Filter.Eventually.of_forall hZeroBelow))
      ⟨hc0.le, le_rfl⟩
  have hAbove : g c = a :=
    atEndpoint hc1 (Set.Icc_subset_Icc hc0.le le_rfl)
      (hFluxAbove.mono fun _ hs => (sub_eq_zero.mp hs).symm)
      ⟨le_rfl, hc1.le⟩
  exact ha.ne' (hAbove.symm.trans hBelow)

end F06FormalEconLab.Ch6_4
