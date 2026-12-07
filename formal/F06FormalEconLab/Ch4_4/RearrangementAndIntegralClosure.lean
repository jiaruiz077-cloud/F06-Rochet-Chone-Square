import F06FormalEconLab.Ch4_4.ProOpen1Closures
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import Mathlib.MeasureTheory.Measure.Haar.Unique

namespace F06FormalEconLab.Ch4_4
open MeasureTheory
open F06FormalEconLab.Ch2

/-- Generalized Chapter 4.4 variational minimizer package valid for ALL `a ≥ 0`
(explicitly covering the `a = 0` boundary endpoint alongside `a > 0`). -/
structure Ch44MinimizerAt (a : ℝ) where
  ha : 0 ≤ a
  v : ℝ × ℝ → ℝ
  hNonneg : ∀ y ∈ unitClosedSquare, 0 ≤ v y
  hConv : ConvexOn ℝ unitClosedSquare v
  hCont : ContinuousOn v unitClosedSquare
  hLip : IsLipschitzOnSquare v
  hMinimizer : ∀ φ : ℝ × ℝ → ℝ,
    ConvexOn ℝ unitClosedSquare φ → ContinuousOn φ unitClosedSquare → IsLipschitzOnSquare φ →
    (∀ y ∈ unitClosedSquare, 0 ≤ φ y) → rochetChoneJ a v ≤ rochetChoneJ a φ
  hMinimizerUnique : ∀ w : ℝ × ℝ → ℝ,
    ConvexOn ℝ unitClosedSquare w → ContinuousOn w unitClosedSquare → IsLipschitzOnSquare w →
    (∀ y ∈ unitClosedSquare, 0 ≤ w y) →
    (∀ φ : ℝ × ℝ → ℝ, ConvexOn ℝ unitClosedSquare φ → ContinuousOn φ unitClosedSquare →
      IsLipschitzOnSquare φ → (∀ y ∈ unitClosedSquare, 0 ≤ φ y) → rochetChoneJ a w ≤ rochetChoneJ a φ) →
    ∀ y ∈ unitClosedSquare, v y = w y

/-- Canonical embedding of `M : Ch2OriginalModel` at any `a > 0` into `Ch44MinimizerAt a`. -/
def Ch44MinimizerAt.ofCh2OriginalModel (M : Ch2OriginalModel) {a : ℝ} (ha : 0 < a) :
    Ch44MinimizerAt a where
  ha := ha.le
  v := M.v a
  hNonneg := M.hNonneg a ha
  hConv := M.hConv a ha
  hCont := M.hCont a ha
  hLip := M.hLip a ha
  hMinimizer := M.hRCMinimizer a ha
  hMinimizerUnique := M.hRCMinimizerUnique a ha.le

/-- Inward coordinate transform `U(t) = F(1 - t₁, 1 - t₂) + (a + 1)(t₁ + t₂)` from Ch. 4.4 §2 (`Lemma 3`). -/
noncomputable def inwardTransform (a : ℝ) (F : ℝ × ℝ → ℝ) (t : ℝ × ℝ) : ℝ :=
  F (1 - t.1, 1 - t.2) + (a + 1) * (t.1 + t.2)

/-- Inverse coordinate transform `φ(y) = W(1 - y₁, 1 - y₂) - (a + 1)((1 - y₁) + (1 - y₂))`. -/
noncomputable def outwardUntransform (a : ℝ) (W : ℝ × ℝ → ℝ) (y : ℝ × ℝ) : ℝ :=
  W (1 - y.1, 1 - y.2) - (a + 1) * ((1 - y.1) + (1 - y.2))

/-- Full reflected-square Rochet–Choné energy `I_D(V) = ∫_{(-1,1)²} {(1/2)|∇V - x|² + V(x)} dx`. -/
noncomputable def reflectedEnergyD (V : ℝ × ℝ → ℝ) : ℝ :=
  rcEnergyOn reflectedSquare 0 V

/-- Isometric involution `τ(y) = (1 - y₁, 1 - y₂)` on `ℝ × ℝ`. -/
def unitFlipHomeo : (ℝ × ℝ) ≃ₜ (ℝ × ℝ) where
  toFun y := (1 - y.1, 1 - y.2)
  invFun y := (1 - y.1, 1 - y.2)
  left_inv y := by ext <;> ring
  right_inv y := by ext <;> ring
  continuous_toFun := (continuous_const.sub continuous_fst).prodMk (continuous_const.sub continuous_snd)
  continuous_invFun := (continuous_const.sub continuous_fst).prodMk (continuous_const.sub continuous_snd)

@[simp] lemma unitFlipHomeo_apply (y : ℝ × ℝ) : unitFlipHomeo y = (1 - y.1, 1 - y.2) := rfl

lemma unitFlip_measurePreserving : MeasurePreserving unitFlipHomeo volume volume := by
  have h1 : MeasurePreserving (fun x : ℝ => 1 - x) volume volume :=
    Measure.measurePreserving_sub_left volume 1
  exact h1.prod h1

lemma unitFlip_preimage_unitOpenSquare :
    unitFlipHomeo ⁻¹' unitOpenSquare = unitOpenSquare := by
  ext y
  change ((0 < 1 - y.1 ∧ 1 - y.1 < 1) ∧ (0 < 1 - y.2 ∧ 1 - y.2 < 1)) ↔
    ((0 < y.1 ∧ y.1 < 1) ∧ (0 < y.2 ∧ y.2 < 1))
  constructor <;> rintro ⟨⟨h1a, h1b⟩, ⟨h2a, h2b⟩⟩ <;> exact ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩

lemma unitFlip_preimage_unitClosedSquare :
    unitFlipHomeo ⁻¹' unitClosedSquare = unitClosedSquare := by
  ext y
  change ((0 ≤ 1 - y.1 ∧ 1 - y.1 ≤ 1) ∧ (0 ≤ 1 - y.2 ∧ 1 - y.2 ≤ 1)) ↔
    ((0 ≤ y.1 ∧ y.1 ≤ 1) ∧ (0 ≤ y.2 ∧ y.2 ≤ 1))
  constructor <;> rintro ⟨⟨h1a, h1b⟩, ⟨h2a, h2b⟩⟩ <;> exact ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩

private lemma integrableOn_unitOpenSquare_of_continuous {f : ℝ × ℝ → ℝ} (hf : Continuous f) :
    IntegrableOn f unitOpenSquare volume := by
  have hK : IsCompact (Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (0 : ℝ) 1) := isCompact_Icc.prod isCompact_Icc
  exact (hf.continuousOn.integrableOn_compact hK).mono_set
    (Set.prod_mono Set.Ioo_subset_Icc_self Set.Ioo_subset_Icc_self)

lemma integral_coordSum_unitOpenSquare :
    (∫ t in unitOpenSquare, (t.1 + t.2 : ℝ) ∂volume) = 1 := by
  have hi : (∫ x in Set.Ioo (0 : ℝ) 1, x ∂volume) = 1 / 2 := by
    rw [setIntegral_congr_set Ioo_ae_eq_Ioc,
      ← intervalIntegral.integral_of_le (zero_le_one : (0 : ℝ) ≤ 1), integral_id]
    norm_num
  have hc : (∫ _ in Set.Ioo (0 : ℝ) 1, (1 : ℝ) ∂volume) = 1 := by
    rw [setIntegral_const, smul_eq_mul, mul_one, Real.volume_real_Ioo_of_le zero_le_one, sub_zero]
  have hFub1 : (∫ t in unitOpenSquare, t.1 ∂volume) =
      (∫ x in Set.Ioo (0 : ℝ) 1, x ∂volume) * (∫ _ in Set.Ioo (0 : ℝ) 1, (1 : ℝ) ∂volume) := by
    have hmul : (fun t : ℝ × ℝ => t.1) = (fun t : ℝ × ℝ => t.1 * (1 : ℝ)) := funext fun t => (mul_one t.1).symm
    rw [hmul]
    exact setIntegral_prod_mul (fun x : ℝ => x) (fun _ : ℝ => (1 : ℝ)) (Set.Ioo (0 : ℝ) 1) (Set.Ioo (0 : ℝ) 1)
  have hFub2 : (∫ t in unitOpenSquare, t.2 ∂volume) =
      (∫ _ in Set.Ioo (0 : ℝ) 1, (1 : ℝ) ∂volume) * (∫ y in Set.Ioo (0 : ℝ) 1, y ∂volume) := by
    have hmul : (fun t : ℝ × ℝ => t.2) = (fun t : ℝ × ℝ => (1 : ℝ) * t.2) := funext fun t => (one_mul t.2).symm
    rw [hmul]
    exact setIntegral_prod_mul (fun _ : ℝ => (1 : ℝ)) (fun y : ℝ => y) (Set.Ioo (0 : ℝ) 1) (Set.Ioo (0 : ℝ) 1)
  rw [integral_add (integrableOn_unitOpenSquare_of_continuous continuous_fst)
    (integrableOn_unitOpenSquare_of_continuous continuous_snd), hFub1, hFub2, hi, hc]
  ring

private lemma hasFDerivAt_of_differentiableAt_grad2D {F : ℝ × ℝ → ℝ} {y : ℝ × ℝ}
    (ht : DifferentiableAt ℝ F y) :
    HasFDerivAt F ((grad2D F y).1 • ContinuousLinearMap.fst ℝ ℝ ℝ +
      (grad2D F y).2 • ContinuousLinearMap.snd ℝ ℝ ℝ) y := by
  refine ht.hasFDerivAt.congr_fderiv ?_
  apply ContinuousLinearMap.ext
  intro z
  have hfst : fderiv ℝ F y (z.1, (0 : ℝ)) = z.1 * (grad2D F y).1 := by
    rw [show (z.1, (0 : ℝ)) = z.1 • ((1 : ℝ), (0 : ℝ)) by ext <;> simp, map_smul, smul_eq_mul]; rfl
  have hsnd : fderiv ℝ F y ((0 : ℝ), z.2) = z.2 * (grad2D F y).2 := by
    rw [show ((0 : ℝ), z.2) = z.2 • ((0 : ℝ), (1 : ℝ)) by ext <;> simp, map_smul, smul_eq_mul]; rfl
  have hsplit : z = (z.1, 0) + (0, z.2) := by ext <;> simp
  calc fderiv ℝ F y z = fderiv ℝ F y ((z.1, 0) + (0, z.2)) := by rw [← hsplit]
    _ = fderiv ℝ F y (z.1, 0) + fderiv ℝ F y (0, z.2) := map_add _ _ _
    _ = ((grad2D F y).1 • ContinuousLinearMap.fst ℝ ℝ ℝ +
         (grad2D F y).2 • ContinuousLinearMap.snd ℝ ℝ ℝ) z := by
      simp [hfst, hsnd, smul_eq_mul]; ring

/-- `inwardTransform` establishes the exact 2D Lebesgue energy shift identity
`I_{0,Q}(inwardTransform a F) = rochetChoneJ a F + (a + 1)` using actual measure preservation
on `(0, 1)²` and a.e. differentiability. -/
theorem inwardTransform_energy_eq
    {a : ℝ} {F : ℝ × ℝ → ℝ}
    (hDiff : ∀ᵐ y ∂(volume.restrict unitOpenSquare), DifferentiableAt ℝ F y)
    (hIntF : IntegrableOn (rcIntegrand a F) unitOpenSquare volume) :
    rcEnergyOn unitOpenSquare 0 (inwardTransform a F) = rochetChoneJ a F + (a + 1) := by
  let U := inwardTransform a F
  have hmp : MeasurePreserving unitFlipHomeo
      (volume.restrict (unitFlipHomeo ⁻¹' unitOpenSquare)) (volume.restrict unitOpenSquare) :=
    unitFlip_measurePreserving.restrict_preimage_emb unitFlipHomeo.measurableEmbedding unitOpenSquare
  rw [unitFlip_preimage_unitOpenSquare] at hmp
  have hDiffFlip : ∀ᵐ t ∂(volume.restrict unitOpenSquare), DifferentiableAt ℝ F (unitFlipHomeo t) :=
    hmp.quasiMeasurePreserving.ae hDiff
  have hComp : ∀ᵐ t ∂(volume.restrict unitOpenSquare),
      rcIntegrand 0 U t = rcIntegrand a F (unitFlipHomeo t) + (a + 1) * (t.1 + t.2) := by
    filter_upwards [hDiffFlip] with t ht
    obtain ⟨hUderiv, hEq⟩ := reflected_quadrant_integrand_eq_rcIntegrand (a := a) (v := F) (t := t)
      (hasFDerivAt_of_differentiableAt_grad2D ht)
    have hg : grad2D U t =
        (-(grad2D F (unitFlipHomeo t)).1 + (a + 1), -(grad2D F (unitFlipHomeo t)).2 + (a + 1)) := by
      have hUderiv' : HasFDerivAt U
          ((-(grad2D F (1 - t.1, 1 - t.2)).1 + (a + 1)) • ContinuousLinearMap.fst ℝ ℝ ℝ +
            (-(grad2D F (1 - t.1, 1 - t.2)).2 + (a + 1)) • ContinuousLinearMap.snd ℝ ℝ ℝ) t := hUderiv
      unfold grad2D
      rw [hUderiv'.fderiv]
      ext <;> simp [smul_eq_mul, unitFlipHomeo_apply] <;> rfl
    unfold rcIntegrand
    rw [hg, zero_add, zero_add]
    simpa [U, inwardTransform, unitFlipHomeo_apply] using hEq
  have hIntFlip : IntegrableOn (fun t => rcIntegrand a F (unitFlipHomeo t)) unitOpenSquare volume := by
    have h := unitFlip_measurePreserving.integrableOn_comp_preimage unitFlipHomeo.measurableEmbedding
      (f := rcIntegrand a F) (s := unitOpenSquare)
    rw [unitFlip_preimage_unitOpenSquare] at h
    exact h.mpr hIntF
  have hIntLin : IntegrableOn (fun t : ℝ × ℝ => (a + 1) * (t.1 + t.2)) unitOpenSquare volume :=
    integrableOn_unitOpenSquare_of_continuous (continuous_const.mul (continuous_fst.add continuous_snd))
  unfold rochetChoneJ rcEnergyOn
  rw [integral_congr_ae hComp, integral_add hIntFlip hIntLin, integral_const_mul,
    integral_coordSum_unitOpenSquare, mul_one]
  have hEqJ : (∫ t in unitOpenSquare, rcIntegrand a F (unitFlipHomeo t) ∂volume) =
      ∫ y in unitOpenSquare, rcIntegrand a F y ∂volume := by
    have hs := unitFlip_measurePreserving.setIntegral_preimage_emb unitFlipHomeo.measurableEmbedding
      (rcIntegrand a F) unitOpenSquare
    simpa [unitFlip_preimage_unitOpenSquare] using hs
  rw [hEqJ]

/-- 1D increasing quantile rearrangement `F↑(s, z)` of `u ↦ F(u, z)` on `[0, 1]`, choosing
`min_u F(u, z)` at the left endpoint `s = 0` as required by Lemma 3 of the upper-boundary closure. -/
noncomputable def sliceSort1 (F : ℝ × ℝ → ℝ) (t : ℝ × ℝ) : ℝ :=
  sInf {c : ℝ | (∃ u ∈ Set.Icc (0 : ℝ) 1, F (u, t.2) ≤ c) ∧
    t.1 ≤ (volume {u ∈ Set.Icc (0 : ℝ) 1 | F (u, t.2) ≤ c}).toReal}

/-- 1D increasing quantile rearrangement in the second coordinate. -/
noncomputable def sliceSort2 (F : ℝ × ℝ → ℝ) (t : ℝ × ℝ) : ℝ :=
  sliceSort1 (fun z => F (z.2, z.1)) (t.2, t.1)

/-- Monotonicity of the quantile rearrangement along the sorted coordinate. -/
theorem sliceSort1_mono {F : ℝ × ℝ → ℝ} {s₁ s₂ z : ℝ}
    (hNonempty : {c : ℝ | (∃ u ∈ Set.Icc (0 : ℝ) 1, F (u, z) ≤ c) ∧
      s₂ ≤ (volume {u ∈ Set.Icc (0 : ℝ) 1 | F (u, z) ≤ c}).toReal}.Nonempty)
    (hBdd : BddBelow {c : ℝ | (∃ u ∈ Set.Icc (0 : ℝ) 1, F (u, z) ≤ c) ∧
      s₁ ≤ (volume {u ∈ Set.Icc (0 : ℝ) 1 | F (u, z) ≤ c}).toReal})
    (hs : s₁ ≤ s₂) :
    sliceSort1 F (s₁, z) ≤ sliceSort1 F (s₂, z) :=
  csInf_le_csInf hBdd hNonempty (fun _ hc => ⟨hc.1, hs.trans hc.2⟩)

/-- Convexity of the 2D slices implies the Minkowski convex-combination inclusion of sublevel fibers,
the core geometric step proving epigraph convexity of `sliceSort1 F`. -/
theorem sliceSort1_minkowski_fiber_inclusion
    {F : ℝ × ℝ → ℝ} (hConv : ConvexOn ℝ unitClosedSquare F)
    {z₁ z₂ c₁ c₂ α β : ℝ} (hz₁ : z₁ ∈ Set.Icc (0 : ℝ) 1) (hz₂ : z₂ ∈ Set.Icc (0 : ℝ) 1)
    (hα : 0 ≤ α) (hβ : 0 ≤ β) (hαβ : α + β = 1)
    {u₁ u₂ : ℝ} (hu₁ : u₁ ∈ Set.Icc (0 : ℝ) 1 ∧ F (u₁, z₁) ≤ c₁)
    (hu₂ : u₂ ∈ Set.Icc (0 : ℝ) 1 ∧ F (u₂, z₂) ≤ c₂) :
    α * u₁ + β * u₂ ∈ Set.Icc (0 : ℝ) 1 ∧
      F (α * u₁ + β * u₂, α * z₁ + β * z₂) ≤ α * c₁ + β * c₂ := by
  have hu : α * u₁ + β * u₂ ∈ Set.Icc (0 : ℝ) 1 :=
    convex_Icc (0 : ℝ) 1 hu₁.1 hu₂.1 hα hβ hαβ
  have hx1 : (u₁, z₁) ∈ unitClosedSquare := ⟨hu₁.1, hz₁⟩
  have hx2 : (u₂, z₂) ∈ unitClosedSquare := ⟨hu₂.1, hz₂⟩
  have hc := hConv.2 hx1 hx2 hα hβ hαβ
  change F (α * u₁ + β * u₂, α * z₁ + β * z₂) ≤ α * F (u₁, z₁) + β * F (u₂, z₂) at hc
  exact ⟨hu, hc.trans (by nlinarith [hu₁.2, hu₂.2])⟩

/-- Strictly increasing obstacles `ψ(s, z) = A * (s + z)` (`A > 0`) are preserved under `sliceSort1`. -/
theorem sliceSort1_preserves_affine_obstacle {F : ℝ × ℝ → ℝ} {A s z : ℝ}
    (hA : 0 < A) (hs : s ∈ Set.Icc (0 : ℝ) 1)
    (hCont : ContinuousOn (fun u : ℝ => F (u, z)) (Set.Icc (0 : ℝ) 1))
    (hObs : ∀ u ∈ Set.Icc (0 : ℝ) 1, A * (u + z) ≤ F (u, z)) :
    A * (s + z) ≤ sliceSort1 F (s, z) := by
  obtain ⟨uMax, _, huMax⟩ := isCompact_Icc.exists_isMaxOn (Set.nonempty_Icc.mpr zero_le_one) hCont
  have hNonempty : {c : ℝ | (∃ u ∈ Set.Icc (0 : ℝ) 1, F (u, z) ≤ c) ∧
      s ≤ (volume {u ∈ Set.Icc (0 : ℝ) 1 | F (u, z) ≤ c}).toReal}.Nonempty := by
    refine ⟨F (uMax, z), ⟨0, ⟨le_rfl, zero_le_one⟩, huMax ⟨le_rfl, zero_le_one⟩⟩, ?_⟩
    have hEq : {u ∈ Set.Icc (0 : ℝ) 1 | F (u, z) ≤ F (uMax, z)} = Set.Icc (0 : ℝ) 1 := by
      ext u; exact ⟨fun h => h.1, fun hu => ⟨hu, huMax hu⟩⟩
    rw [hEq, Real.volume_Icc]
    simpa using hs.2
  apply le_csInf hNonempty
  rintro c ⟨⟨u₀, hu₀, hFu₀⟩, hsVol⟩
  by_cases hs0 : s = 0
  · subst hs0
    have h1 := hObs u₀ hu₀
    nlinarith [mul_le_mul_of_nonneg_left hu₀.1 hA.le]
  · have hspos : 0 < s := lt_of_le_of_ne hs.1 (Ne.symm hs0)
    by_contra! hc
    have hle : ∀ u ∈ Set.Icc (0 : ℝ) 1, F (u, z) ≤ c → u ≤ max 0 (c / A - z) := by
      intro u hu hFu
      have h1 : A * (u + z) ≤ c := (hObs u hu).trans hFu
      have h2 : u + z ≤ c / A := (le_div_iff₀' hA).mpr h1
      exact le_max_of_le_right (by linarith)
    have hsub : {u ∈ Set.Icc (0 : ℝ) 1 | F (u, z) ≤ c} ⊆ Set.Icc (0 : ℝ) (max 0 (c / A - z)) :=
      fun u hu => ⟨hu.1.1, hle u hu.1 hu.2⟩
    have hm := measure_mono (μ := volume) hsub
    have hfin : volume (Set.Icc (0 : ℝ) (max (0 : ℝ) (c / A - z))) ≠ ⊤ := by
      rw [Real.volume_Icc]; exact ENNReal.ofReal_ne_top
    have htoReal : (volume {u ∈ Set.Icc (0 : ℝ) 1 | F (u, z) ≤ c}).toReal ≤
        (volume (Set.Icc (0 : ℝ) (max (0 : ℝ) (c / A - z)))).toReal :=
      ENNReal.toReal_mono hfin hm
    rw [Real.volume_Icc, sub_zero, ENNReal.toReal_ofReal (le_max_left 0 _)] at htoReal
    have hlt_s : max (0 : ℝ) (c / A - z) < s :=
      max_lt hspos (by have : c / A < s + z := (div_lt_iff₀' hA).mpr hc; linarith)
    linarith

/-- Clean standard Polya–Szegő / Hardy–Littlewood 1D slice increasing-rearrangement interface
for `rochetChoneJ`: captures only the published 1D H¹ Dirichlet contraction (`Lemmas 2 & 3` of Proof A),
zero F06 conclusions. -/
structure PolyaSzegoSliceRearrangement (a : ℝ) (v : ℝ × ℝ → ℝ) where
  hSortedConv1 : ConvexOn ℝ unitClosedSquare (sliceSort1 v)
  hSortedCont1 : ContinuousOn (sliceSort1 v) unitClosedSquare
  hSortedLip1 : IsLipschitzOnSquare (sliceSort1 v)
  hSortedNonneg1 : ∀ y ∈ unitClosedSquare, 0 ≤ sliceSort1 v y
  hSortedEnergy1 : rochetChoneJ a (sliceSort1 v) ≤ rochetChoneJ a v
  hSortedConv2 : ConvexOn ℝ unitClosedSquare (sliceSort2 v)
  hSortedCont2 : ContinuousOn (sliceSort2 v) unitClosedSquare
  hSortedLip2 : IsLipschitzOnSquare (sliceSort2 v)
  hSortedNonneg2 : ∀ y ∈ unitClosedSquare, 0 ≤ sliceSort2 v y
  hSortedEnergy2 : rochetChoneJ a (sliceSort2 v) ≤ rochetChoneJ a v
  hInwardSortedConv1 : ConvexOn ℝ unitClosedSquare (sliceSort1 (inwardTransform a v))
  hInwardSortedCont1 : ContinuousOn (sliceSort1 (inwardTransform a v)) unitClosedSquare
  hInwardSortedLip1 : IsLipschitzOnSquare (sliceSort1 (inwardTransform a v))
  hInwardSortedEnergy1 : rcEnergyOn unitOpenSquare 0 (sliceSort1 (inwardTransform a v)) ≤
    rcEnergyOn unitOpenSquare 0 (inwardTransform a v)
  hInwardSortedConv2 : ConvexOn ℝ unitClosedSquare (sliceSort2 (inwardTransform a v))
  hInwardSortedCont2 : ContinuousOn (sliceSort2 (inwardTransform a v)) unitClosedSquare
  hInwardSortedLip2 : IsLipschitzOnSquare (sliceSort2 (inwardTransform a v))
  hInwardSortedEnergy2 : rcEnergyOn unitOpenSquare 0 (sliceSort2 (inwardTransform a v)) ≤
    rcEnergyOn unitOpenSquare 0 (inwardTransform a v)

private lemma inward_untransform_eq_of_energy_le
    {a : ℝ} (Mmin : Ch44MinimizerAt a)
    (hDiffV : ∀ᵐ y ∂(volume.restrict unitOpenSquare), DifferentiableAt ℝ Mmin.v y)
    (hIntV : IntegrableOn (rcIntegrand a Mmin.v) unitOpenSquare volume)
    (W : ℝ × ℝ → ℝ)
    (hWconv : ConvexOn ℝ unitClosedSquare W)
    (hWcont : ContinuousOn W unitClosedSquare)
    (hWlip : IsLipschitzOnSquare W)
    (hWobs : ∀ t ∈ unitClosedSquare, (a + 1) * (t.1 + t.2) ≤ W t)
    (hDiffW : ∀ᵐ y ∂(volume.restrict unitOpenSquare), DifferentiableAt ℝ (outwardUntransform a W) y)
    (hIntW : IntegrableOn (rcIntegrand a (outwardUntransform a W)) unitOpenSquare volume)
    (hEn : rcEnergyOn unitOpenSquare 0 W ≤ rcEnergyOn unitOpenSquare 0 (inwardTransform a Mmin.v)) :
    ∀ y ∈ unitClosedSquare, inwardTransform a Mmin.v y = W y := by
  let U := inwardTransform a Mmin.v
  let φ := outwardUntransform a W
  have hA : 0 < a + 1 := by linarith [Mmin.ha]
  have hFlipMap : Set.MapsTo unitFlipHomeo unitClosedSquare unitClosedSquare := fun y hy => by
    rw [← unitFlip_preimage_unitClosedSquare] at hy; exact hy
  have hφConv : ConvexOn ℝ unitClosedSquare φ := by
    refine ⟨convex_Icc (0 : ℝ) 1 |>.prod (convex_Icc (0 : ℝ) 1), fun x hx y hy α β hα hβ hαβ => ?_⟩
    have hpt : (1 - (α * x.1 + β * y.1), 1 - (α * x.2 + β * y.2)) =
        α • (1 - x.1, 1 - x.2) + β • (1 - y.1, 1 - y.2) := by
      ext <;> simp only [smul_eq_mul]
      · calc 1 - (α * x.1 + β * y.1) = (α + β) - (α * x.1 + β * y.1) := by rw [hαβ]
          _ = α * (1 - x.1) + β * (1 - y.1) := by ring
      · calc 1 - (α * x.2 + β * y.2) = (α + β) - (α * x.2 + β * y.2) := by rw [hαβ]
          _ = α * (1 - x.2) + β * (1 - y.2) := by ring
    have hxy := hWconv.2 (hFlipMap hx) (hFlipMap hy) hα hβ hαβ
    have hxy' : W (1 - (α * x.1 + β * y.1), 1 - (α * x.2 + β * y.2)) ≤
        α * W (1 - x.1, 1 - x.2) + β * W (1 - y.1, 1 - y.2) := by
      change W (α • unitFlipHomeo x + β • unitFlipHomeo y) ≤ _ at hxy
      simp only [unitFlipHomeo_apply, smul_eq_mul] at hxy
      rw [← hpt] at hxy
      exact hxy
    have hlin : (a + 1) * ((1 - (α * x.1 + β * y.1)) + (1 - (α * x.2 + β * y.2))) =
        α * ((a + 1) * ((1 - x.1) + (1 - x.2))) + β * ((a + 1) * ((1 - y.1) + (1 - y.2))) := by
      calc (a + 1) * ((1 - (α * x.1 + β * y.1)) + (1 - (α * x.2 + β * y.2)))
          = (a + 1) * ((α + β) * 2 - α * (x.1 + x.2) - β * (y.1 + y.2)) := by rw [hαβ]; ring
        _ = α * ((a + 1) * ((1 - x.1) + (1 - x.2))) + β * ((a + 1) * ((1 - y.1) + (1 - y.2))) := by ring
    change W (1 - (α * x.1 + β * y.1), 1 - (α * x.2 + β * y.2)) -
        (a + 1) * ((1 - (α * x.1 + β * y.1)) + (1 - (α * x.2 + β * y.2))) ≤
      α * (W (1 - x.1, 1 - x.2) - (a + 1) * ((1 - x.1) + (1 - x.2))) +
        β * (W (1 - y.1, 1 - y.2) - (a + 1) * ((1 - y.1) + (1 - y.2)))
    linarith
  have hφCont : ContinuousOn φ unitClosedSquare :=
    (hWcont.comp unitFlipHomeo.continuous_toFun.continuousOn hFlipMap).sub
      (continuous_const.mul ((continuous_const.sub continuous_fst).add (continuous_const.sub continuous_snd))).continuousOn
  have hφLip : IsLipschitzOnSquare φ := by
    rcases hWlip with ⟨L, hL0, hLipW⟩
    refine ⟨L + (a + 1), by positivity, fun x hx y hy => ?_⟩
    have hW := hLipW (1 - x.1, 1 - x.2) (hFlipMap hx) (1 - y.1, 1 - y.2) (hFlipMap hy)
    have h1 : |(1 - x.1) - (1 - y.1)| = |x.1 - y.1| := by rw [show (1 - x.1) - (1 - y.1) = -(x.1 - y.1) by ring, abs_neg]
    have h2 : |(1 - x.2) - (1 - y.2)| = |x.2 - y.2| := by rw [show (1 - x.2) - (1 - y.2) = -(x.2 - y.2) by ring, abs_neg]
    rw [h1, h2] at hW
    have hLdiff : |((a + 1) * ((1 - x.1) + (1 - x.2))) - ((a + 1) * ((1 - y.1) + (1 - y.2)))| ≤
        (a + 1) * (|x.1 - y.1| + |x.2 - y.2|) := by
      rw [show ((a + 1) * ((1 - x.1) + (1 - x.2))) - ((a + 1) * ((1 - y.1) + (1 - y.2))) =
        (-(a + 1)) * ((x.1 - y.1) + (x.2 - y.2)) by ring, abs_mul, abs_neg, abs_of_pos hA]
      exact mul_le_mul_of_nonneg_left (abs_add_le _ _) hA.le
    dsimp [φ, outwardUntransform]
    calc |W (1 - x.1, 1 - x.2) - (a + 1) * (1 - x.1 + (1 - x.2)) -
          (W (1 - y.1, 1 - y.2) - (a + 1) * (1 - y.1 + (1 - y.2)))|
        = |(W (1 - x.1, 1 - x.2) - W (1 - y.1, 1 - y.2)) -
          ((a + 1) * (1 - x.1 + (1 - x.2)) - (a + 1) * (1 - y.1 + (1 - y.2)))| := by congr 1; ring
      _ ≤ |W (1 - x.1, 1 - x.2) - W (1 - y.1, 1 - y.2)| +
          |(a + 1) * (1 - x.1 + (1 - x.2)) - (a + 1) * (1 - y.1 + (1 - y.2))| := by simpa using abs_sub _ _
      _ ≤ (L + (a + 1)) * (|x.1 - y.1| + |x.2 - y.2|) := by nlinarith
  have hφNonneg : ∀ y ∈ unitClosedSquare, 0 ≤ φ y := fun y hy => by
    have ho := hWobs (1 - y.1, 1 - y.2) (hFlipMap hy)
    dsimp [φ, outwardUntransform]; linarith
  have hShiftW := inwardTransform_energy_eq (a := a) (F := φ) hDiffW hIntW
  have hShiftV := inwardTransform_energy_eq (a := a) (F := Mmin.v) hDiffV hIntV
  have hW_eq_inw : rcEnergyOn unitOpenSquare 0 (inwardTransform a φ) = rcEnergyOn unitOpenSquare 0 W := by
    congr 1; funext t; unfold inwardTransform φ outwardUntransform
    rw [show 1 - (1 - t.1) = t.1 by ring, show 1 - (1 - t.2) = t.2 by ring]; ring
  rw [hW_eq_inw] at hShiftW
  have hJle : rochetChoneJ a φ ≤ rochetChoneJ a Mmin.v := by linarith
  have hvEqφ := Mmin.hMinimizerUnique φ hφConv hφCont hφLip hφNonneg
    (fun ψ hc hs hl hn => hJle.trans (Mmin.hMinimizer ψ hc hs hl hn))
  intro y hy
  have hv := hvEqφ (1 - y.1, 1 - y.2) (hFlipMap hy)
  dsimp [U, inwardTransform]
  rw [hv]
  dsimp [φ, outwardUntransform]
  rw [show 1 - (1 - y.1) = y.1 by ring, show 1 - (1 - y.2) = y.2 by ring]
  ring

/-- **Closed `hUpperSlope` for all `a ≥ 0`** directly from minimization + Polya–Szegő slice
rearrangement on `inwardTransform a v` (proving Lemma 3 of Proof A inside Lean). -/
theorem ch44_hUpperSlope_of_rearrangement
    {a : ℝ} (Mmin : Ch44MinimizerAt a) (hPS : PolyaSzegoSliceRearrangement a Mmin.v)
    (hDiffV : ∀ᵐ y ∂(volume.restrict unitOpenSquare), DifferentiableAt ℝ Mmin.v y)
    (hIntV : IntegrableOn (rcIntegrand a Mmin.v) unitOpenSquare volume)
    (hDiff1 : ∀ᵐ y ∂(volume.restrict unitOpenSquare),
      DifferentiableAt ℝ (outwardUntransform a (sliceSort1 (inwardTransform a Mmin.v))) y)
    (hInt1 : IntegrableOn (rcIntegrand a (outwardUntransform a (sliceSort1 (inwardTransform a Mmin.v)))) unitOpenSquare volume)
    (hDiff2 : ∀ᵐ y ∂(volume.restrict unitOpenSquare),
      DifferentiableAt ℝ (outwardUntransform a (sliceSort2 (inwardTransform a Mmin.v))) y)
    (hInt2 : IntegrableOn (rcIntegrand a (outwardUntransform a (sliceSort2 (inwardTransform a Mmin.v)))) unitOpenSquare volume) :
    (∀ x y : ℝ × ℝ, x ∈ unitClosedSquare → y ∈ unitClosedSquare → x.1 ≤ y.1 → x.2 ≤ y.2 →
      inwardTransform a Mmin.v x ≤ inwardTransform a Mmin.v y) ∧
    (∀ x y : ℝ × ℝ, x ∈ unitClosedSquare → y ∈ unitClosedSquare → x.1 ≤ y.1 → x.2 ≤ y.2 →
      0 ≤ Mmin.v y - Mmin.v x ∧ Mmin.v y - Mmin.v x ≤ (a + 1) * ((y.1 - x.1) + (y.2 - x.2))) := by
  let U := inwardTransform a Mmin.v
  let U1 := sliceSort1 U
  let U2 := sliceSort2 U
  have hA : 0 < a + 1 := by linarith [Mmin.ha]
  have hFlipMap : Set.MapsTo unitFlipHomeo unitClosedSquare unitClosedSquare := fun y hy => by
    rw [← unitFlip_preimage_unitClosedSquare] at hy; exact hy
  have hUCont : ContinuousOn U unitClosedSquare :=
    (Mmin.hCont.comp unitFlipHomeo.continuous_toFun.continuousOn hFlipMap).add
      (continuous_const.mul (continuous_fst.add continuous_snd)).continuousOn
  have hUobs : ∀ t ∈ unitClosedSquare, (a + 1) * (t.1 + t.2) ≤ U t := fun t ht => by
    have hnt := Mmin.hNonneg (1 - t.1, 1 - t.2) (hFlipMap ht)
    dsimp [U, inwardTransform]; linarith
  have hU1_obs : ∀ t ∈ unitClosedSquare, (a + 1) * (t.1 + t.2) ≤ U1 t := fun t ht =>
    sliceSort1_preserves_affine_obstacle hA ht.1
      (hUCont.comp (continuous_id.prodMk continuous_const).continuousOn (fun u hu => ⟨hu, ht.2⟩))
      (fun u hu => hUobs (u, t.2) ⟨hu, ht.2⟩)
  have hU2_obs : ∀ t ∈ unitClosedSquare, (a + 1) * (t.1 + t.2) ≤ U2 t := fun t ht => by
    have hSwapCont : ContinuousOn (fun u : ℝ => U (t.1, u)) (Set.Icc (0 : ℝ) 1) :=
      hUCont.comp ((continuous_const.prodMk continuous_id).continuousOn) (fun u hu => ⟨ht.1, hu⟩)
    have hSwapObs : ∀ u ∈ Set.Icc (0 : ℝ) 1, (a + 1) * (u + t.1) ≤ U (t.1, u) := fun u hu => by
      rw [add_comm u t.1]; exact hUobs (t.1, u) ⟨ht.1, hu⟩
    have hs := sliceSort1_preserves_affine_obstacle (F := fun z : ℝ × ℝ => U (z.2, z.1)) hA ht.2
      (by simpa using hSwapCont) hSwapObs
    simpa [U2, sliceSort2, U, add_comm t.2 t.1] using hs
  have hEq1 := inward_untransform_eq_of_energy_le Mmin hDiffV hIntV U1
    hPS.hInwardSortedConv1 hPS.hInwardSortedCont1 hPS.hInwardSortedLip1 hU1_obs hDiff1 hInt1 hPS.hInwardSortedEnergy1
  have hEq2 := inward_untransform_eq_of_energy_le Mmin hDiffV hIntV U2
    hPS.hInwardSortedConv2 hPS.hInwardSortedCont2 hPS.hInwardSortedLip2 hU2_obs hDiff2 hInt2 hPS.hInwardSortedEnergy2
  have hUmono1 (x₁ x₂ z : ℝ) (hx₁ : x₁ ∈ Set.Icc (0 : ℝ) 1) (hx₂ : x₂ ∈ Set.Icc (0 : ℝ) 1)
      (hz : z ∈ Set.Icc (0 : ℝ) 1) (hx : x₁ ≤ x₂) : U (x₁, z) ≤ U (x₂, z) := by
    dsimp [U]
    rw [hEq1 (x₁, z) ⟨hx₁, hz⟩, hEq1 (x₂, z) ⟨hx₂, hz⟩]
    have hContSlice : ContinuousOn (fun u : ℝ => U (u, z)) (Set.Icc (0 : ℝ) 1) :=
      hUCont.comp (continuous_id.prodMk continuous_const).continuousOn (fun u hu => ⟨hu, hz⟩)
    obtain ⟨uMax, _, huMax⟩ := isCompact_Icc.exists_isMaxOn (Set.nonempty_Icc.mpr zero_le_one) hContSlice
    refine sliceSort1_mono ?_ ⟨0, fun c hc => by rcases hc.1 with ⟨u, hu, hcu⟩; have := hUobs (u, z) ⟨hu, hz⟩; nlinarith [hu.1, hz.1]⟩ hx
    refine ⟨U (uMax, z), ⟨0, ⟨le_rfl, zero_le_one⟩, huMax ⟨le_rfl, zero_le_one⟩⟩, ?_⟩
    have heq : {u ∈ Set.Icc (0 : ℝ) 1 | U (u, z) ≤ U (uMax, z)} = Set.Icc (0 : ℝ) 1 := by
      ext u; exact ⟨fun h => h.1, fun hu => ⟨hu, huMax hu⟩⟩
    rw [heq, Real.volume_Icc]; simpa using hx₂.2
  have hUmono2 (z x₁ x₂ : ℝ) (hz : z ∈ Set.Icc (0 : ℝ) 1) (hx₁ : x₁ ∈ Set.Icc (0 : ℝ) 1)
      (hx₂ : x₂ ∈ Set.Icc (0 : ℝ) 1) (hx : x₁ ≤ x₂) : U (z, x₁) ≤ U (z, x₂) := by
    dsimp [U]
    rw [hEq2 (z, x₁) ⟨hz, hx₁⟩, hEq2 (z, x₂) ⟨hz, hx₂⟩]
    have hContSlice : ContinuousOn (fun u : ℝ => U (z, u)) (Set.Icc (0 : ℝ) 1) :=
      hUCont.comp (continuous_const.prodMk continuous_id).continuousOn (fun u hu => ⟨hz, hu⟩)
    obtain ⟨uMax, _, huMax⟩ := isCompact_Icc.exists_isMaxOn (Set.nonempty_Icc.mpr zero_le_one) hContSlice
    refine sliceSort1_mono ?_ ⟨0, fun c hc => by rcases hc.1 with ⟨u, hu, hcu⟩; have := hUobs (z, u) ⟨hz, hu⟩; nlinarith [hu.1, hz.1]⟩ hx
    refine ⟨U (z, uMax), ⟨0, ⟨le_rfl, zero_le_one⟩, huMax ⟨le_rfl, zero_le_one⟩⟩, ?_⟩
    have heq : {u ∈ Set.Icc (0 : ℝ) 1 | U (z, u) ≤ U (z, uMax)} = Set.Icc (0 : ℝ) 1 := by
      ext u; exact ⟨fun h => h.1, fun hu => ⟨hu, huMax hu⟩⟩
    rw [heq, Real.volume_Icc]; simpa using hx₂.2
  have hUmono : ∀ x y : ℝ × ℝ, x ∈ unitClosedSquare → y ∈ unitClosedSquare → x.1 ≤ y.1 → x.2 ≤ y.2 → U x ≤ U y :=
    fun x y hx hy hx1 hx2 => (hUmono1 x.1 y.1 x.2 hx.1 hy.1 hx.2 hx1).trans (hUmono2 y.1 x.2 y.2 hy.1 hx.2 hy.2 hx2)
  refine ⟨hUmono, ?_⟩
  have hVmono : ∀ x y : ℝ × ℝ, x ∈ unitClosedSquare → y ∈ unitClosedSquare → x.1 ≤ y.1 → x.2 ≤ y.2 → Mmin.v x ≤ Mmin.v y := by
    have hv1 := Mmin.hMinimizerUnique (sliceSort1 Mmin.v) hPS.hSortedConv1 hPS.hSortedCont1
      hPS.hSortedLip1 hPS.hSortedNonneg1 (fun ψ hc hs hl hn => hPS.hSortedEnergy1.trans (Mmin.hMinimizer ψ hc hs hl hn))
    have hv2 := Mmin.hMinimizerUnique (sliceSort2 Mmin.v) hPS.hSortedConv2 hPS.hSortedCont2
      hPS.hSortedLip2 hPS.hSortedNonneg2 (fun ψ hc hs hl hn => hPS.hSortedEnergy2.trans (Mmin.hMinimizer ψ hc hs hl hn))
    have hV1 : ∀ x₁ x₂ z : ℝ, x₁ ∈ Set.Icc (0 : ℝ) 1 → x₂ ∈ Set.Icc (0 : ℝ) 1 → z ∈ Set.Icc (0 : ℝ) 1 →
        x₁ ≤ x₂ → Mmin.v (x₁, z) ≤ Mmin.v (x₂, z) := by
      intro x₁ x₂ z hx₁ hx₂ hz hx
      rw [hv1 (x₁, z) ⟨hx₁, hz⟩, hv1 (x₂, z) ⟨hx₂, hz⟩]
      have hContSlice : ContinuousOn (fun u : ℝ => Mmin.v (u, z)) (Set.Icc (0 : ℝ) 1) :=
        Mmin.hCont.comp (continuous_id.prodMk continuous_const).continuousOn (fun u hu => ⟨hu, hz⟩)
      obtain ⟨uMax, _, huMax⟩ := isCompact_Icc.exists_isMaxOn (Set.nonempty_Icc.mpr zero_le_one) hContSlice
      refine sliceSort1_mono ?_ ⟨0, fun c hc => by rcases hc.1 with ⟨u, hu, hcu⟩; exact (Mmin.hNonneg (u, z) ⟨hu, hz⟩).trans hcu⟩ hx
      refine ⟨Mmin.v (uMax, z), ⟨0, ⟨le_rfl, zero_le_one⟩, huMax ⟨le_rfl, zero_le_one⟩⟩, ?_⟩
      have heq : {u ∈ Set.Icc (0 : ℝ) 1 | Mmin.v (u, z) ≤ Mmin.v (uMax, z)} = Set.Icc (0 : ℝ) 1 := by
        ext u; exact ⟨fun h => h.1, fun hu => ⟨hu, huMax hu⟩⟩
      rw [heq, Real.volume_Icc]; simpa using hx₂.2
    have hV2 : ∀ z x₁ x₂ : ℝ, z ∈ Set.Icc (0 : ℝ) 1 → x₁ ∈ Set.Icc (0 : ℝ) 1 → x₂ ∈ Set.Icc (0 : ℝ) 1 →
        x₁ ≤ x₂ → Mmin.v (z, x₁) ≤ Mmin.v (z, x₂) := by
      intro z x₁ x₂ hz hx₁ hx₂ hx
      rw [hv2 (z, x₁) ⟨hz, hx₁⟩, hv2 (z, x₂) ⟨hz, hx₂⟩]
      have hContSlice : ContinuousOn (fun u : ℝ => Mmin.v (z, u)) (Set.Icc (0 : ℝ) 1) :=
        Mmin.hCont.comp (continuous_const.prodMk continuous_id).continuousOn (fun u hu => ⟨hz, hu⟩)
      obtain ⟨uMax, _, huMax⟩ := isCompact_Icc.exists_isMaxOn (Set.nonempty_Icc.mpr zero_le_one) hContSlice
      refine sliceSort1_mono ?_ ⟨0, fun c hc => by rcases hc.1 with ⟨u, hu, hcu⟩; exact (Mmin.hNonneg (z, u) ⟨hz, hu⟩).trans hcu⟩ hx
      refine ⟨Mmin.v (z, uMax), ⟨0, ⟨le_rfl, zero_le_one⟩, huMax ⟨le_rfl, zero_le_one⟩⟩, ?_⟩
      have heq : {u ∈ Set.Icc (0 : ℝ) 1 | Mmin.v (z, u) ≤ Mmin.v (z, uMax)} = Set.Icc (0 : ℝ) 1 := by
        ext u; exact ⟨fun h => h.1, fun hu => ⟨hu, huMax hu⟩⟩
      rw [heq, Real.volume_Icc]; simpa using hx₂.2
    exact fun x y hx hy hx1 hx2 => (hV1 x.1 y.1 x.2 hx.1 hy.1 hx.2 hx1).trans (hV2 y.1 x.2 y.2 hy.1 hx.2 hy.2 hx2)
  intro x y hx hy hx1 hx2
  refine ⟨sub_nonneg.mpr (hVmono x y hx hy hx1 hx2), ?_⟩
  have hflip := hUmono (1 - y.1, 1 - y.2) (1 - x.1, 1 - x.2) (hFlipMap hy) (hFlipMap hx) (by linarith) (by linarith)
  dsimp [U, inwardTransform] at hflip
  rw [show 1 - (1 - y.1) = y.1 by ring, show 1 - (1 - y.2) = y.2 by ring,
    show 1 - (1 - x.1) = x.1 by ring, show 1 - (1 - x.2) = x.2 by ring] at hflip
  linarith

/-- Sign-reflection homeomorphism `(x₁, x₂) ↦ (s₁ * x₁, s₂ * x₂)` (`sᵢ ∈ {±1}`) on `ℝ × ℝ`. -/
def signReflectHomeo (s₁ s₂ : Bool) : (ℝ × ℝ) ≃ₜ (ℝ × ℝ) where
  toFun t := (if s₁ then t.1 else -t.1, if s₂ then t.2 else -t.2)
  invFun t := (if s₁ then t.1 else -t.1, if s₂ then t.2 else -t.2)
  left_inv t := by cases s₁ <;> cases s₂ <;> ext <;> simp
  right_inv t := by cases s₁ <;> cases s₂ <;> ext <;> simp
  continuous_toFun := by cases s₁ <;> cases s₂ <;> continuity
  continuous_invFun := by cases s₁ <;> cases s₂ <;> continuity

@[simp] lemma signReflectHomeo_apply (s₁ s₂ : Bool) (t : ℝ × ℝ) :
    signReflectHomeo s₁ s₂ t = (if s₁ then t.1 else -t.1, if s₂ then t.2 else -t.2) := rfl

lemma signReflect_hasFDerivAt (s₁ s₂ : Bool) (t : ℝ × ℝ) :
    HasFDerivAt (signReflectHomeo s₁ s₂)
      (((if s₁ then (1 : ℝ) else -1) • ContinuousLinearMap.fst ℝ ℝ ℝ).prod
       ((if s₂ then (1 : ℝ) else -1) • ContinuousLinearMap.snd ℝ ℝ ℝ)) t := by
  have h1 : HasFDerivAt (fun x : ℝ × ℝ => if s₁ then x.1 else -x.1)
      ((if s₁ then (1 : ℝ) else -1) • ContinuousLinearMap.fst ℝ ℝ ℝ) t := by
    cases s₁
    · exact (((ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt (x := t)).neg).congr_fderiv (by
        ext z <;> simp)
    · exact ((ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt (x := t)).congr_fderiv (by
        ext z <;> simp)
  have h2 : HasFDerivAt (fun x : ℝ × ℝ => if s₂ then x.2 else -x.2)
      ((if s₂ then (1 : ℝ) else -1) • ContinuousLinearMap.snd ℝ ℝ ℝ) t := by
    cases s₂
    · exact (((ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt (x := t)).neg).congr_fderiv (by
        ext z <;> simp)
    · exact ((ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt (x := t)).congr_fderiv (by
        ext z <;> simp)
  exact h1.prodMk h2

lemma signReflect_measurePreserving (s₁ s₂ : Bool) :
    MeasurePreserving (signReflectHomeo s₁ s₂) volume volume := by
  have hmp : ∀ b : Bool, MeasurePreserving (fun x : ℝ => if b then x else -x) volume volume := by
    intro b; cases b
    · exact Measure.measurePreserving_neg volume
    · exact MeasurePreserving.id volume
  exact (hmp s₁).prod (hmp s₂)

lemma open_axes_measure_zero_in_reflectedSquare :
    volume {x ∈ reflectedSquare | x.1 = 0 ∨ x.2 = 0} = 0 := by
  have hsub : {x ∈ reflectedSquare | x.1 = 0 ∨ x.2 = 0} ⊆
      ({0} ×ˢ Set.univ) ∪ (Set.univ ×ˢ ({0} : Set ℝ)) := by
    rintro ⟨x₁, x₂⟩ ⟨_, h | h⟩
    · left; exact ⟨h, Set.mem_univ _⟩
    · right; exact ⟨Set.mem_univ _, h⟩
  apply measure_mono_null hsub
  rw [measure_union_null]
  · change (volume.prod volume) ({0} ×ˢ Set.univ) = 0
    simp [Measure.prod_prod]
  · change (volume.prod volume) (Set.univ ×ˢ ({0} : Set ℝ)) = 0
    simp [Measure.prod_prod]

private lemma rcIntegrand_quadrant_pullback
    {V : ℝ × ℝ → ℝ} (s₁ s₂ : Bool)
    (hDiff : ∀ᵐ t ∂(volume.restrict unitOpenSquare), DifferentiableAt ℝ V (signReflectHomeo s₁ s₂ t)) :
    ∀ᵐ t ∂(volume.restrict unitOpenSquare),
      rcIntegrand 0 V (signReflectHomeo s₁ s₂ t) = rcIntegrand 0 (V ∘ signReflectHomeo s₁ s₂) t := by
  filter_upwards [hDiff] with t ht
  let R := signReflectHomeo s₁ s₂
  let σ₁ : ℝ := if s₁ then 1 else -1
  let σ₂ : ℝ := if s₂ then 1 else -1
  have hComp := ht.hasFDerivAt.comp t (signReflect_hasFDerivAt s₁ s₂ t)
  have hg1 : (grad2D (V ∘ R) t).1 = σ₁ * (grad2D V (R t)).1 := by
    unfold grad2D
    change (fderiv ℝ (V ∘ R) t) (1, 0) = σ₁ * ((fderiv ℝ V (R t)) (1, 0))
    rw [hComp.fderiv]
    have heval : (((σ₁ • ContinuousLinearMap.fst ℝ ℝ ℝ).prod (σ₂ • ContinuousLinearMap.snd ℝ ℝ ℝ)) (1, 0)) =
        σ₁ • ((1 : ℝ), (0 : ℝ)) := by
      ext <;> dsimp [σ₁, σ₂] <;> cases s₁ <;> cases s₂ <;> norm_num
    change (fderiv ℝ V (R t)) (((σ₁ • ContinuousLinearMap.fst ℝ ℝ ℝ).prod (σ₂ • ContinuousLinearMap.snd ℝ ℝ ℝ)) (1, 0)) = _
    rw [heval, map_smul, smul_eq_mul]
  have hg2 : (grad2D (V ∘ R) t).2 = σ₂ * (grad2D V (R t)).2 := by
    unfold grad2D
    change (fderiv ℝ (V ∘ R) t) (0, 1) = σ₂ * ((fderiv ℝ V (R t)) (0, 1))
    rw [hComp.fderiv]
    have heval : (((σ₁ • ContinuousLinearMap.fst ℝ ℝ ℝ).prod (σ₂ • ContinuousLinearMap.snd ℝ ℝ ℝ)) (0, 1)) =
        σ₂ • ((0 : ℝ), (1 : ℝ)) := by
      ext <;> dsimp [σ₁, σ₂] <;> cases s₁ <;> cases s₂ <;> norm_num
    change (fderiv ℝ V (R t)) (((σ₁ • ContinuousLinearMap.fst ℝ ℝ ℝ).prod (σ₂ • ContinuousLinearMap.snd ℝ ℝ ℝ)) (0, 1)) = _
    rw [heval, map_smul, smul_eq_mul]
  unfold rcIntegrand sqDist2D
  rw [hg1, hg2]
  cases s₁ <;> cases s₂ <;> dsimp [σ₁, σ₂, R, signReflectHomeo] <;> ring

/-- Exact 4-quadrant energy decomposition of `reflectedEnergyD V = ∫_D {(1/2)|∇V - x|² + V} dx`
without any abstract real-number quadrature assumption. -/
theorem reflectedEnergyD_eq_sum_four_quadrants
    {V : ℝ × ℝ → ℝ}
    (hDiffV : ∀ᵐ x ∂(volume.restrict reflectedSquare), DifferentiableAt ℝ V x)
    (hIntV : IntegrableOn (rcIntegrand 0 V) reflectedSquare volume) :
    reflectedEnergyD V =
      rcEnergyOn unitOpenSquare 0 (V ∘ signReflectHomeo true true) +
      rcEnergyOn unitOpenSquare 0 (V ∘ signReflectHomeo true false) +
      rcEnergyOn unitOpenSquare 0 (V ∘ signReflectHomeo false true) +
      rcEnergyOn unitOpenSquare 0 (V ∘ signReflectHomeo false false) := by
  let Q1 := signReflectHomeo true true '' unitOpenSquare
  let Q2 := signReflectHomeo true false '' unitOpenSquare
  let Q3 := signReflectHomeo false true '' unitOpenSquare
  let Q4 := signReflectHomeo false false '' unitOpenSquare
  have hQ_sub (s₁ s₂ : Bool) : signReflectHomeo s₁ s₂ '' unitOpenSquare ⊆ reflectedSquare := by
    rintro _ ⟨⟨t₁, t₂⟩, ⟨⟨h1a, h1b⟩, ⟨h2a, h2b⟩⟩, rfl⟩
    cases s₁ <;> cases s₂ <;> dsimp [signReflectHomeo] <;> exact ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩
  have hPre (s₁ s₂ : Bool) :
      signReflectHomeo s₁ s₂ ⁻¹' (signReflectHomeo s₁ s₂ '' unitOpenSquare) = unitOpenSquare :=
    (signReflectHomeo s₁ s₂).toEquiv.preimage_image unitOpenSquare
  have hUnion : reflectedSquare =ᵐ[volume] (Q1 ∪ Q2 ∪ Q3 ∪ Q4 : Set (ℝ × ℝ)) := by
    apply ae_iff.2
    have hDiffSet : (reflectedSquare \ (Q1 ∪ Q2 ∪ Q3 ∪ Q4)) ∪ ((Q1 ∪ Q2 ∪ Q3 ∪ Q4) \ reflectedSquare) ⊆
        {x ∈ reflectedSquare | x.1 = 0 ∨ x.2 = 0} := by
      rintro ⟨x₁, x₂⟩ (⟨hxR, hnot⟩ | ⟨hin, hnotR⟩)
      · refine ⟨hxR, ?_⟩
        by_contra! hx0
        apply hnot
        rcases hxR with ⟨⟨h1a, h1b⟩, ⟨h2a, h2b⟩⟩
        rcases lt_or_gt_of_ne hx0.1 with hx1l | hx1g <;> rcases lt_or_gt_of_ne hx0.2 with hx2l | hx2g
        · right; exact ⟨(-x₁, -x₂), ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩, by simp [signReflectHomeo]⟩
        · left; right; exact ⟨(-x₁, x₂), ⟨⟨by linarith, by linarith⟩, ⟨hx2g, h2b⟩⟩, by simp [signReflectHomeo]⟩
        · left; left; right; exact ⟨(x₁, -x₂), ⟨⟨hx1g, h1b⟩, ⟨by linarith, by linarith⟩⟩, by simp [signReflectHomeo]⟩
        · left; left; left; exact ⟨(x₁, x₂), ⟨⟨hx1g, h1b⟩, ⟨hx2g, h2b⟩⟩, by simp [signReflectHomeo]⟩
      · exfalso; apply hnotR
        rcases hin with ((h | h) | h) | h
        · exact hQ_sub true true h
        · exact hQ_sub true false h
        · exact hQ_sub false true h
        · exact hQ_sub false false h
    exact measure_mono_null (fun x hx => by
      by_cases hxR : x ∈ reflectedSquare
      · exact hDiffSet (Or.inl ⟨hxR, fun h => hx (iff_of_true hxR h)⟩)
      · refine hDiffSet (Or.inr ⟨?_, hxR⟩)
        by_contra h
        exact hx (iff_of_false hxR h))
      open_axes_measure_zero_in_reflectedSquare
  have hQopen (s₁ s₂ : Bool) : MeasurableSet (signReflectHomeo s₁ s₂ '' unitOpenSquare) :=
    ((signReflectHomeo s₁ s₂).isOpenMap _ (isOpen_Ioo.prod isOpen_Ioo)).measurableSet
  have hDisj (s₁ s₂ t₁ t₂ : Bool) (hne : (s₁, s₂) ≠ (t₁, t₂)) :
      Disjoint (signReflectHomeo s₁ s₂ '' unitOpenSquare) (signReflectHomeo t₁ t₂ '' unitOpenSquare) := by
    rw [Set.disjoint_left]
    rintro x ⟨⟨a₁, a₂⟩, ha, rfl⟩ ⟨⟨b₁, b₂⟩, hb, heq⟩
    have hb1 := hb.1; have hb2 := hb.2; have ha1 := ha.1; have ha2 := ha.2
    cases s₁ <;> cases s₂ <;> cases t₁ <;> cases t₂ <;> simp [signReflectHomeo] at heq hne <;>
      first | contradiction | linarith [hb1.1, hb1.2, hb2.1, hb2.2, ha1.1, ha1.2, ha2.1, ha2.2]
  have hSplit :
      (∫ x in reflectedSquare, rcIntegrand 0 V x ∂volume) =
      (∫ x in Q1, rcIntegrand 0 V x ∂volume) +
      (∫ x in Q2, rcIntegrand 0 V x ∂volume) +
      (∫ x in Q3, rcIntegrand 0 V x ∂volume) +
      (∫ x in Q4, rcIntegrand 0 V x ∂volume) := by
    rw [setIntegral_congr_set hUnion]
    have hi1 : IntegrableOn (rcIntegrand 0 V) Q1 volume := hIntV.mono_set (hQ_sub true true)
    have hi2 : IntegrableOn (rcIntegrand 0 V) Q2 volume := hIntV.mono_set (hQ_sub true false)
    have hi3 : IntegrableOn (rcIntegrand 0 V) Q3 volume := hIntV.mono_set (hQ_sub false true)
    have hi4 : IntegrableOn (rcIntegrand 0 V) Q4 volume := hIntV.mono_set (hQ_sub false false)
    rw [setIntegral_union (Disjoint.union_left (Disjoint.union_left
          (hDisj true true false false (by decide)) (hDisj true false false false (by decide)))
          (hDisj false true false false (by decide))) (hQopen false false)
          ((hi1.union hi2).union hi3) hi4]
    rw [setIntegral_union (Disjoint.union_left (hDisj true true false true (by decide))
          (hDisj true false false true (by decide))) (hQopen false true) (hi1.union hi2) hi3]
    rw [setIntegral_union (hDisj true true true false (by decide)) (hQopen true false) hi1 hi2]
  have hTerm (s₁ s₂ : Bool) :
      (∫ x in signReflectHomeo s₁ s₂ '' unitOpenSquare, rcIntegrand 0 V x ∂volume) =
      rcEnergyOn unitOpenSquare 0 (V ∘ signReflectHomeo s₁ s₂) := by
    have hPreEq := (signReflect_measurePreserving s₁ s₂).setIntegral_preimage_emb
      (signReflectHomeo s₁ s₂).measurableEmbedding (rcIntegrand 0 V)
      (signReflectHomeo s₁ s₂ '' unitOpenSquare)
    rw [hPre s₁ s₂] at hPreEq
    rw [← hPreEq]
    have hmp : MeasurePreserving (signReflectHomeo s₁ s₂) (volume.restrict unitOpenSquare)
        (volume.restrict (signReflectHomeo s₁ s₂ '' unitOpenSquare)) := by
      have h := (signReflect_measurePreserving s₁ s₂).restrict_preimage_emb
        (signReflectHomeo s₁ s₂).measurableEmbedding (signReflectHomeo s₁ s₂ '' unitOpenSquare)
      rwa [hPre s₁ s₂] at h
    exact integral_congr_ae (rcIntegrand_quadrant_pullback s₁ s₂
      (hmp.quasiMeasurePreserving.ae (ae_mono (Measure.restrict_mono (hQ_sub s₁ s₂) le_rfl) hDiffV)))
  unfold reflectedEnergyD rcEnergyOn at *
  rw [hSplit, hTerm true true, hTerm true false, hTerm false true, hTerm false false]

/-- Even reflection of `U = inwardTransform a v` has exact full-square energy `4 * (rochetChoneJ a v + (a + 1))`,
and beats every feasible convex competitor `V` on `[-1, 1]²` (`a ≥ 0` via `Ch44MinimizerAt`, `a > 0` via `Ch2OriginalModel`). -/
theorem evenReflect_real_integral_minimality
    {a : ℝ} (Mmin : Ch44MinimizerAt a)
    {V : ℝ × ℝ → ℝ}
    (hVconv : ConvexOn ℝ closedReflectedSquare V)
    (hVcont : ContinuousOn V closedReflectedSquare)
    (hVlip : ∃ L : ℝ, 0 ≤ L ∧ ∀ x ∈ closedReflectedSquare, ∀ z ∈ closedReflectedSquare,
      |V x - V z| ≤ L * (|x.1 - z.1| + |x.2 - z.2|))
    (hVObs : ∀ x ∈ closedReflectedSquare, (a + 1) * (|x.1| + |x.2|) ≤ V x)
    (hDiffV : ∀ᵐ x ∂(volume.restrict reflectedSquare), DifferentiableAt ℝ V x)
    (hIntV : IntegrableOn (rcIntegrand 0 V) reflectedSquare volume)
    (hIntQ : ∀ s₁ s₂ : Bool, IntegrableOn (rcIntegrand 0 (V ∘ signReflectHomeo s₁ s₂)) unitOpenSquare volume)
    (hDiffU : ∀ᵐ t ∂(volume.restrict unitOpenSquare), DifferentiableAt ℝ Mmin.v t)
    (hIntU : IntegrableOn (rcIntegrand a Mmin.v) unitOpenSquare volume)
    (hDiffW : ∀ᵐ x ∂(volume.restrict reflectedSquare),
      DifferentiableAt ℝ (evenReflect (inwardTransform a Mmin.v)) x)
    (hIntW : IntegrableOn (rcIntegrand 0 (evenReflect (inwardTransform a Mmin.v))) reflectedSquare volume) :
    let U := inwardTransform a Mmin.v
    let W := evenReflect U
    reflectedEnergyD W = 4 * (rochetChoneJ a Mmin.v + (a + 1)) ∧
    reflectedEnergyD W ≤ reflectedEnergyD V := by
  intro U W
  have hFourW : reflectedEnergyD W = 4 * (rochetChoneJ a Mmin.v + (a + 1)) := by
    rw [reflectedEnergyD_eq_sum_four_quadrants hDiffW hIntW]
    have hComp (s₁ s₂ : Bool) :
        rcEnergyOn unitOpenSquare 0 (W ∘ signReflectHomeo s₁ s₂) = rcEnergyOn unitOpenSquare 0 U := by
      unfold rcEnergyOn
      refine setIntegral_congr_fun (isOpen_Ioo.prod isOpen_Ioo).measurableSet ?_
      intro t ht
      have hW_eq : Set.EqOn (W ∘ signReflectHomeo s₁ s₂) U unitOpenSquare := by
        intro z hz
        dsimp [W, evenReflect, absReflect, signReflectHomeo]
        cases s₁ <;> cases s₂ <;> simp [abs_of_pos hz.1.1, abs_of_pos hz.2.1]
      have hGradEq : grad2D (W ∘ signReflectHomeo s₁ s₂) t = grad2D U t := by
        have ho := (isOpen_Ioo.prod isOpen_Ioo).eventually_mem ht
        have hev : (W ∘ signReflectHomeo s₁ s₂) =ᶠ[nhds t] U := ho.mono (fun z hz => hW_eq hz)
        unfold grad2D
        rw [hev.fderiv_eq]
      unfold rcIntegrand
      rw [hGradEq, hW_eq ht]
    rw [hComp true true, hComp true false, hComp false true, hComp false false,
      inwardTransform_energy_eq hDiffU hIntU]
    ring
  refine ⟨hFourW, ?_⟩
  rw [hFourW, reflectedEnergyD_eq_sum_four_quadrants hDiffV hIntV]
  have hQuadMin (s₁ s₂ : Bool) :
      rochetChoneJ a Mmin.v + (a + 1) ≤ rcEnergyOn unitOpenSquare 0 (V ∘ signReflectHomeo s₁ s₂) := by
    let VR : ℝ × ℝ → ℝ := V ∘ signReflectHomeo s₁ s₂
    let φR : ℝ × ℝ → ℝ := outwardUntransform a VR
    have hMap2 : Set.MapsTo (signReflectHomeo s₁ s₂) unitClosedSquare closedReflectedSquare := by
      intro t ht
      rcases ht with ⟨⟨h1a, h1b⟩, ⟨h2a, h2b⟩⟩
      cases s₁ <;> cases s₂ <;> simp [signReflectHomeo_apply, closedReflectedSquare] <;>
        exact ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩
    have hVRconv : ConvexOn ℝ unitClosedSquare VR := by
      refine ⟨convex_Icc (0 : ℝ) 1 |>.prod (convex_Icc (0 : ℝ) 1), fun x hx y hy α β hα hβ hαβ => ?_⟩
      have hxy := hVconv.2 (hMap2 hx) (hMap2 hy) hα hβ hαβ
      have hpt : signReflectHomeo s₁ s₂ (α • x + β • y) =
          α • signReflectHomeo s₁ s₂ x + β • signReflectHomeo s₁ s₂ y := by
        cases s₁ <;> cases s₂ <;> ext <;> simp [signReflectHomeo, smul_eq_mul] <;> ring
      change V (signReflectHomeo s₁ s₂ (α • x + β • y)) ≤ _
      rw [hpt]
      exact hxy
    have hVRcont : ContinuousOn VR unitClosedSquare :=
      hVcont.comp (signReflectHomeo s₁ s₂).continuous_toFun.continuousOn hMap2
    rcases hVlip with ⟨L, hL0, hLipV⟩
    have hVRlip : IsLipschitzOnSquare VR := by
      refine ⟨L, hL0, fun x hx y hy => ?_⟩
      have hl := hLipV (signReflectHomeo s₁ s₂ x) (hMap2 hx) (signReflectHomeo s₁ s₂ y) (hMap2 hy)
      have ha1 : |(signReflectHomeo s₁ s₂ x).1 - (signReflectHomeo s₁ s₂ y).1| = |x.1 - y.1| := by
        cases s₁ <;> simp [signReflectHomeo_apply]
        rw [show -x.1 + y.1 = -(x.1 - y.1) by ring, abs_neg]
      have ha2 : |(signReflectHomeo s₁ s₂ x).2 - (signReflectHomeo s₁ s₂ y).2| = |x.2 - y.2| := by
        cases s₂ <;> simp [signReflectHomeo_apply]
        rw [show -x.2 + y.2 = -(x.2 - y.2) by ring, abs_neg]
      rwa [ha1, ha2] at hl
    have hVRObs : ∀ t ∈ unitClosedSquare, (a + 1) * (t.1 + t.2) ≤ VR t := fun t ht => by
      have ho := hVObs (signReflectHomeo s₁ s₂ t) (hMap2 ht)
      have he1 : |(signReflectHomeo s₁ s₂ t).1| = t.1 := by
        cases s₁ <;> simp [signReflectHomeo, abs_of_nonneg ht.1.1]
      have he2 : |(signReflectHomeo s₁ s₂ t).2| = t.2 := by
        cases s₂ <;> simp [signReflectHomeo, abs_of_nonneg ht.2.1]
      rwa [he1, he2] at ho
    have hFlipMap : Set.MapsTo unitFlipHomeo unitClosedSquare unitClosedSquare := fun y hy => by
      rw [← unitFlip_preimage_unitClosedSquare] at hy; exact hy
    have hA : 0 < a + 1 := by linarith [Mmin.ha]
    have hφConv : ConvexOn ℝ unitClosedSquare φR := by
      refine ⟨convex_Icc (0 : ℝ) 1 |>.prod (convex_Icc (0 : ℝ) 1), fun x hx y hy α β hα hβ hαβ => ?_⟩
      have hxy := hVRconv.2 (hFlipMap hx) (hFlipMap hy) hα hβ hαβ
      have hpt : (1 - (α * x.1 + β * y.1), 1 - (α * x.2 + β * y.2)) =
          α • (1 - x.1, 1 - x.2) + β • (1 - y.1, 1 - y.2) := by
        ext <;> simp only [smul_eq_mul]
        · calc 1 - (α * x.1 + β * y.1) = (α + β) - (α * x.1 + β * y.1) := by rw [hαβ]
            _ = α * (1 - x.1) + β * (1 - y.1) := by ring
        · calc 1 - (α * x.2 + β * y.2) = (α + β) - (α * x.2 + β * y.2) := by rw [hαβ]
            _ = α * (1 - x.2) + β * (1 - y.2) := by ring
      have hxy' : VR (1 - (α * x.1 + β * y.1), 1 - (α * x.2 + β * y.2)) ≤
          α * VR (1 - x.1, 1 - x.2) + β * VR (1 - y.1, 1 - y.2) := by
        change VR (α • unitFlipHomeo x + β • unitFlipHomeo y) ≤ _ at hxy
        simp only [unitFlipHomeo_apply, smul_eq_mul] at hxy
        rw [← hpt] at hxy
        exact hxy
      have hlin : (a + 1) * ((1 - (α * x.1 + β * y.1)) + (1 - (α * x.2 + β * y.2))) =
          α * ((a + 1) * ((1 - x.1) + (1 - x.2))) + β * ((a + 1) * ((1 - y.1) + (1 - y.2))) := by
        calc (a + 1) * ((1 - (α * x.1 + β * y.1)) + (1 - (α * x.2 + β * y.2)))
            = (a + 1) * ((α + β) * 2 - α * (x.1 + x.2) - β * (y.1 + y.2)) := by rw [hαβ]; ring
          _ = α * ((a + 1) * ((1 - x.1) + (1 - x.2))) + β * ((a + 1) * ((1 - y.1) + (1 - y.2))) := by ring
      change VR (1 - (α * x.1 + β * y.1), 1 - (α * x.2 + β * y.2)) -
          (a + 1) * ((1 - (α * x.1 + β * y.1)) + (1 - (α * x.2 + β * y.2))) ≤
        α * (VR (1 - x.1, 1 - x.2) - (a + 1) * ((1 - x.1) + (1 - x.2))) +
          β * (VR (1 - y.1, 1 - y.2) - (a + 1) * ((1 - y.1) + (1 - y.2)))
      linarith
    have hφCont : ContinuousOn φR unitClosedSquare :=
      (hVRcont.comp unitFlipHomeo.continuous_toFun.continuousOn hFlipMap).sub
        (continuous_const.mul ((continuous_const.sub continuous_fst).add (continuous_const.sub continuous_snd))).continuousOn
    have hφLip : IsLipschitzOnSquare φR := by
      rcases hVRlip with ⟨L', _, hLipVR⟩
      refine ⟨L' + (a + 1), by positivity, fun x hx y hy => ?_⟩
      have hW := hLipVR (1 - x.1, 1 - x.2) (hFlipMap hx) (1 - y.1, 1 - y.2) (hFlipMap hy)
      have h1 : |(1 - x.1) - (1 - y.1)| = |x.1 - y.1| := by rw [show (1 - x.1) - (1 - y.1) = -(x.1 - y.1) by ring, abs_neg]
      have h2 : |(1 - x.2) - (1 - y.2)| = |x.2 - y.2| := by rw [show (1 - x.2) - (1 - y.2) = -(x.2 - y.2) by ring, abs_neg]
      rw [h1, h2] at hW
      have hLdiff : |((a + 1) * ((1 - x.1) + (1 - x.2))) - ((a + 1) * ((1 - y.1) + (1 - y.2)))| ≤
          (a + 1) * (|x.1 - y.1| + |x.2 - y.2|) := by
        rw [show ((a + 1) * ((1 - x.1) + (1 - x.2))) - ((a + 1) * ((1 - y.1) + (1 - y.2))) =
          (-(a + 1)) * ((x.1 - y.1) + (x.2 - y.2)) by ring, abs_mul, abs_neg, abs_of_pos hA]
        exact mul_le_mul_of_nonneg_left (abs_add_le _ _) hA.le
      dsimp [φR, outwardUntransform]
      calc |VR (1 - x.1, 1 - x.2) - (a + 1) * (1 - x.1 + (1 - x.2)) -
            (VR (1 - y.1, 1 - y.2) - (a + 1) * (1 - y.1 + (1 - y.2)))|
          = |(VR (1 - x.1, 1 - x.2) - VR (1 - y.1, 1 - y.2)) -
            ((a + 1) * (1 - x.1 + (1 - x.2)) - (a + 1) * (1 - y.1 + (1 - y.2)))| := by congr 1; ring
        _ ≤ |VR (1 - x.1, 1 - x.2) - VR (1 - y.1, 1 - y.2)| +
            |(a + 1) * (1 - x.1 + (1 - x.2)) - (a + 1) * (1 - y.1 + (1 - y.2))| := by simpa using abs_sub _ _
        _ ≤ (L' + (a + 1)) * (|x.1 - y.1| + |x.2 - y.2|) := by nlinarith
    have hφNonneg : ∀ y ∈ unitClosedSquare, 0 ≤ φR y := fun y hy => by
      have ho := hVRObs (1 - y.1, 1 - y.2) (hFlipMap hy)
      dsimp [φR, outwardUntransform]; linarith
    have hRC := Mmin.hMinimizer φR hφConv hφCont hφLip hφNonneg
    have hQsub : signReflectHomeo s₁ s₂ '' unitOpenSquare ⊆ reflectedSquare := by
      rintro _ ⟨⟨t₁, t₂⟩, ⟨⟨h1a, h1b⟩, ⟨h2a, h2b⟩⟩, rfl⟩
      cases s₁ <;> cases s₂ <;> dsimp [signReflectHomeo] <;> exact ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩
    have hPreQ : signReflectHomeo s₁ s₂ ⁻¹' (signReflectHomeo s₁ s₂ '' unitOpenSquare) = unitOpenSquare :=
      (signReflectHomeo s₁ s₂).toEquiv.preimage_image unitOpenSquare
    have hFlip : MeasurePreserving unitFlipHomeo (volume.restrict unitOpenSquare) (volume.restrict unitOpenSquare) := by
      have h := unitFlip_measurePreserving.restrict_preimage_emb unitFlipHomeo.measurableEmbedding unitOpenSquare
      rwa [unitFlip_preimage_unitOpenSquare] at h
    have hQmp : MeasurePreserving (signReflectHomeo s₁ s₂) (volume.restrict unitOpenSquare)
        (volume.restrict (signReflectHomeo s₁ s₂ '' unitOpenSquare)) := by
      have h := (signReflect_measurePreserving s₁ s₂).restrict_preimage_emb
        (signReflectHomeo s₁ s₂).measurableEmbedding (signReflectHomeo s₁ s₂ '' unitOpenSquare)
      rwa [hPreQ] at h
    have hDiffQ : ∀ᵐ y ∂(volume.restrict (signReflectHomeo s₁ s₂ '' unitOpenSquare)), DifferentiableAt ℝ V y :=
      ae_mono (Measure.restrict_mono hQsub le_rfl) hDiffV
    have hDiffVR : ∀ᵐ y ∂(volume.restrict unitOpenSquare), DifferentiableAt ℝ VR y := by
      filter_upwards [hQmp.quasiMeasurePreserving.ae hDiffQ] with y hy
      exact hy.comp y (signReflect_hasFDerivAt s₁ s₂ y).differentiableAt
    have hDiffVR_flip : ∀ᵐ y ∂(volume.restrict unitOpenSquare), DifferentiableAt ℝ VR (unitFlipHomeo y) :=
      hFlip.quasiMeasurePreserving.ae hDiffVR
    have hDiffφR : ∀ᵐ y ∂(volume.restrict unitOpenSquare), DifferentiableAt ℝ φR y := by
      filter_upwards [hDiffVR_flip] with y hy
      have hFlipD : DifferentiableAt ℝ unitFlipHomeo y :=
        (((ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt (x := y)).const_sub 1 |>.prodMk
          (((ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt (x := y)).const_sub 1)).differentiableAt
      have hLinD : DifferentiableAt ℝ (fun z : ℝ × ℝ => (a + 1) * ((1 - z.1) + (1 - z.2))) y :=
        ((differentiableAt_const (a + 1)).mul
          (((differentiableAt_const 1).sub differentiableAt_id.fst).add
           ((differentiableAt_const 1).sub differentiableAt_id.snd)))
      exact (hy.comp y hFlipD).sub hLinD
    have hIntφR : IntegrableOn (rcIntegrand a φR) unitOpenSquare volume := by
      have hmp := unitFlip_measurePreserving.integrableOn_comp_preimage unitFlipHomeo.measurableEmbedding
        (f := rcIntegrand 0 VR) (s := unitOpenSquare)
      rw [unitFlip_preimage_unitOpenSquare] at hmp
      have hIntBack := hmp.mpr (hIntQ s₁ s₂)
      have hIntLin : IntegrableOn (fun y : ℝ × ℝ => (a + 1) * ((1 - y.1) + (1 - y.2))) unitOpenSquare volume :=
        integrableOn_unitOpenSquare_of_continuous
          (continuous_const.mul ((continuous_const.sub continuous_fst).add (continuous_const.sub continuous_snd)))
      refine (hIntBack.sub hIntLin).congr_fun_ae ?_
      filter_upwards [hDiffVR_flip] with y hy
      have hLinMap : HasFDerivAt unitFlipHomeo
          ((-ContinuousLinearMap.fst ℝ ℝ ℝ).prod (-ContinuousLinearMap.snd ℝ ℝ ℝ)) y :=
        ((ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt (x := y) |>.const_sub 1).prodMk
          ((ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt (x := y) |>.const_sub 1)
      have hGradVR := hasFDerivAt_of_differentiableAt_grad2D hy
      have hLinSub : HasFDerivAt (fun z : ℝ × ℝ => (a + 1) * ((1 - z.1) + (1 - z.2)))
          ((-(a + 1)) • ContinuousLinearMap.fst ℝ ℝ ℝ + (-(a + 1)) • ContinuousLinearMap.snd ℝ ℝ ℝ) y := by
        have h1 := ((ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt (x := y)).const_sub 1
        have h2 := ((ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt (x := y)).const_sub 1
        refine ((h1.add h2).const_mul (a + 1)).congr_fderiv ?_
        apply ContinuousLinearMap.ext; intro z; simp [smul_eq_mul]; ring
      have hCompφ : HasFDerivAt φR
          (((grad2D VR (unitFlipHomeo y)).1 • ContinuousLinearMap.fst ℝ ℝ ℝ +
              (grad2D VR (unitFlipHomeo y)).2 • ContinuousLinearMap.snd ℝ ℝ ℝ).comp
              ((-ContinuousLinearMap.fst ℝ ℝ ℝ).prod (-ContinuousLinearMap.snd ℝ ℝ ℝ)) -
            ((-(a + 1)) • ContinuousLinearMap.fst ℝ ℝ ℝ + (-(a + 1)) • ContinuousLinearMap.snd ℝ ℝ ℝ)) y :=
        (hGradVR.comp y hLinMap).sub hLinSub
      have hGradφ : grad2D φR y = (-(grad2D VR (unitFlipHomeo y)).1 + (a + 1), -(grad2D VR (unitFlipHomeo y)).2 + (a + 1)) := by
        unfold grad2D
        change (fderiv ℝ φR y (1, 0), fderiv ℝ φR y (0, 1)) = _
        rw [hCompφ.fderiv]
        ext
        · simp [smul_eq_mul, unitFlipHomeo_apply]; unfold grad2D; ring
        · simp [smul_eq_mul, unitFlipHomeo_apply]; unfold grad2D; ring
      have hg1 : grad2D (fun z => VR (1 - z.1, 1 - z.2) - (a + 1) * (1 - z.1 + (1 - z.2))) y = grad2D φR y := rfl
      show (rcIntegrand 0 VR (unitFlipHomeo y) - (a + 1) * (1 - y.1 + (1 - y.2))) = rcIntegrand a φR y
      unfold rcIntegrand sqDist2D
      rw [← hg1]
      dsimp [φR, outwardUntransform] at hGradφ
      rw [show grad2D (fun z => VR (1 - z.1, 1 - z.2) - (a + 1) * (1 - z.1 + (1 - z.2))) y =
        (-(grad2D VR (unitFlipHomeo y)).1 + (a + 1), -(grad2D VR (unitFlipHomeo y)).2 + (a + 1)) from hGradφ]
      simp only [unitFlipHomeo_apply, φR, outwardUntransform]
      ring
    have hShift := inwardTransform_energy_eq hDiffφR hIntφR
    have hinw : rcEnergyOn unitOpenSquare 0 (inwardTransform a φR) = rcEnergyOn unitOpenSquare 0 VR := by
      congr 1; funext t; unfold inwardTransform φR outwardUntransform
      rw [show 1 - (1 - t.1) = t.1 by ring, show 1 - (1 - t.2) = t.2 by ring]; ring
    linarith
  have q1 := hQuadMin true true
  have q2 := hQuadMin true false
  have q3 := hQuadMin false true
  have q4 := hQuadMin false false
  linarith

end F06FormalEconLab.Ch4_4
