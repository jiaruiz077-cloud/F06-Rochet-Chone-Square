import F06FormalEconLab.Ch4.NortheastDiskDefs

namespace F06FormalEconLab.Ch4
open MeasureTheory

/-- 1. Ch. 4 §§4.1–4.2: every open product `p ∈ (a, a+1)²` has strictly negative perturbed outward boundary
fluxes along all 4 square edges under `3(r + ε)_+ n`; every `z ∈ ∂Q` admits an explicit unit outward
supporting normal; and for any continuous `v` on `[0, 1]²` (`a ≥ 0`) satisfying the Eq. (1) boundary
comparison exclusion and MRZ Theorem 1.1 no-interior-segment/zero-slope condition, `p` has a unique
supporting interior singleton `{y₀}` in `(0, 1)²`. -/
theorem openProductSquare_boundary_flux_neg_and_interior_contact
    {a : ℝ} {p : ℝ × ℝ} (hp : p ∈ openProductSquare a) :
    let d := min (min (p.1 - a) (a + 1 - p.1)) (min (p.2 - a) (a + 1 - p.2))
    0 < d ∧
    (∀ z ∈ F06FormalEconLab.Ch2.unitBoundary, ∃ n : ℝ × ℝ,
      n.1 ^ 2 + n.2 ^ 2 = 1 ∧
      ∀ y ∈ F06FormalEconLab.Ch2.unitClosedSquare, (y.1 - z.1) * n.1 + (y.2 - z.2) * n.2 ≤ 0) ∧
    (∀ (z n : ℝ × ℝ) (ε : ℝ),
      z ∈ F06FormalEconLab.Ch2.unitBoundary →
      n.1 ^ 2 + n.2 ^ 2 = 1 →
      (∀ y ∈ F06FormalEconLab.Ch2.unitClosedSquare,
        (y.1 - z.1) * n.1 + (y.2 - z.2) * n.2 ≤ 0) →
      0 < ε → ε < d / 3 →
      let g := fun y : ℝ × ℝ =>
        (p.1 + 3 * max ((y.1 - z.1) * n.1 + (y.2 - z.2) * n.2 + ε) 0 * n.1,
         p.2 + 3 * max ((y.1 - z.1) * n.1 + (y.2 - z.2) * n.2 + ε) 0 * n.2)
      (∀ y₂ ∈ Set.Icc (0 : ℝ) 1, (g (1, y₂)).1 - (a + 1) < 0) ∧
      (∀ y₂ ∈ Set.Icc (0 : ℝ) 1, -((g (0, y₂)).1 - a) < 0) ∧
      (∀ y₁ ∈ Set.Icc (0 : ℝ) 1, (g (y₁, 1)).2 - (a + 1) < 0) ∧
      (∀ y₁ ∈ Set.Icc (0 : ℝ) 1, -((g (y₁, 0)).2 - a) < 0)) ∧
    ∀ {v : ℝ × ℝ → ℝ}, 0 ≤ a →
      ContinuousOn v F06FormalEconLab.Ch2.unitClosedSquare →
      (∀ (c₀ : ℝ) (z n : ℝ × ℝ) (ε : ℝ),
        F06FormalEconLab.Ch2.IsSupportingAffine v c₀ p →
        z ∈ F06FormalEconLab.Ch2.unitBoundary →
        z ∈ F06FormalEconLab.Ch2.affineContactSet v c₀ p →
        n.1 ^ 2 + n.2 ^ 2 = 1 →
        (∀ y ∈ F06FormalEconLab.Ch2.unitClosedSquare,
          (y.1 - z.1) * n.1 + (y.2 - z.2) * n.2 ≤ 0) →
        0 < ε → ε < d / 3 →
        let g := fun y : ℝ × ℝ =>
          (p.1 + 3 * max ((y.1 - z.1) * n.1 + (y.2 - z.2) * n.2 + ε) 0 * n.1,
           p.2 + 3 * max ((y.1 - z.1) * n.1 + (y.2 - z.2) * n.2 + ε) 0 * n.2)
        ((∀ y₂ ∈ Set.Icc (0 : ℝ) 1, (g (1, y₂)).1 - (a + 1) < 0) ∧
         (∀ y₂ ∈ Set.Icc (0 : ℝ) 1, -((g (0, y₂)).1 - a) < 0) ∧
         (∀ y₁ ∈ Set.Icc (0 : ℝ) 1, (g (y₁, 1)).2 - (a + 1) < 0) ∧
         (∀ y₁ ∈ Set.Icc (0 : ℝ) 1, -((g (y₁, 0)).2 - a) < 0)) → False) →
      (∀ c₀ : ℝ, F06FormalEconLab.Ch2.IsSupportingAffine v c₀ p →
        (F06FormalEconLab.Ch2.affineContactSet v c₀ p ∩ F06FormalEconLab.Ch2.unitBoundary = ∅) →
        (F06FormalEconLab.Ch2.affineContactSet v c₀ p).Subsingleton) →
      ∃ c₀ : ℝ, F06FormalEconLab.Ch2.IsSupportingAffine v c₀ p ∧
        ∃ y₀ ∈ F06FormalEconLab.Ch2.unitOpenSquare,
          F06FormalEconLab.Ch2.affineContactSet v c₀ p = {y₀} := by
  let d := min (min (p.1 - a) (a + 1 - p.1)) (min (p.2 - a) (a + 1 - p.2))
  obtain ⟨⟨hp₁, hp₁'⟩, ⟨hp₂, hp₂'⟩⟩ := hp
  have hd : 0 < d := lt_min (lt_min (by linarith) (by linarith))
    (lt_min (by linarith) (by linarith))
  have hnormal (z : ℝ × ℝ) (hz : z ∈ F06FormalEconLab.Ch2.unitBoundary) :
      ∃ n : ℝ × ℝ, n.1 ^ 2 + n.2 ^ 2 = 1 ∧
        ∀ y ∈ F06FormalEconLab.Ch2.unitClosedSquare,
          (y.1 - z.1) * n.1 + (y.2 - z.2) * n.2 ≤ 0 := by
    rcases hz with ⟨⟨⟨hz₁, hz₁'⟩, ⟨hz₂, hz₂'⟩⟩, hout⟩
    have hedge : z.1 = 0 ∨ z.1 = 1 ∨ z.2 = 0 ∨ z.2 = 1 := by
      by_contra! hn
      exact hout ⟨⟨lt_of_le_of_ne hz₁ (Ne.symm hn.1), lt_of_le_of_ne hz₁' hn.2.1⟩,
        ⟨lt_of_le_of_ne hz₂ (Ne.symm hn.2.2.1), lt_of_le_of_ne hz₂' hn.2.2.2⟩⟩
    rcases hedge with h | h | h | h
    · refine ⟨(-1, 0), by norm_num, ?_⟩
      intro y hy
      norm_num [h]
      exact hy.1.1
    · refine ⟨(1, 0), by norm_num, ?_⟩
      intro y hy
      simpa [h] using (sub_nonpos.mpr hy.1.2 : y.1 - 1 ≤ 0)
    · refine ⟨(0, -1), by norm_num, ?_⟩
      intro y hy
      norm_num [h]
      exact hy.2.1
    · refine ⟨(0, 1), by norm_num, ?_⟩
      intro y hy
      simpa [h] using (sub_nonpos.mpr hy.2.2 : y.2 - 1 ≤ 0)
  have hflux (z n : ℝ × ℝ) (ε : ℝ) (_ : z ∈ F06FormalEconLab.Ch2.unitBoundary)
      (hn : n.1 ^ 2 + n.2 ^ 2 = 1)
      (hs : ∀ y ∈ F06FormalEconLab.Ch2.unitClosedSquare,
        (y.1 - z.1) * n.1 + (y.2 - z.2) * n.2 ≤ 0)
      (hε : 0 < ε) (hεd : ε < d / 3) :
      let g := fun y : ℝ × ℝ =>
        (p.1 + 3 * max ((y.1 - z.1) * n.1 + (y.2 - z.2) * n.2 + ε) 0 * n.1,
         p.2 + 3 * max ((y.1 - z.1) * n.1 + (y.2 - z.2) * n.2 + ε) 0 * n.2)
      (∀ y₂ ∈ Set.Icc (0 : ℝ) 1, (g (1, y₂)).1 - (a + 1) < 0) ∧
      (∀ y₂ ∈ Set.Icc (0 : ℝ) 1, -((g (0, y₂)).1 - a) < 0) ∧
      (∀ y₁ ∈ Set.Icc (0 : ℝ) 1, (g (y₁, 1)).2 - (a + 1) < 0) ∧
      (∀ y₁ ∈ Set.Icc (0 : ℝ) 1, -((g (y₁, 0)).2 - a) < 0) := by
    have hn₁ : |n.1| ≤ 1 := by
      apply abs_le.mpr
      constructor <;> nlinarith [sq_nonneg n.2]
    have hn₂ : |n.2| ≤ 1 := by
      apply abs_le.mpr
      constructor <;> nlinarith [sq_nonneg n.1]
    have hpert (y : ℝ × ℝ) (hy : y ∈ F06FormalEconLab.Ch2.unitClosedSquare)
        (u : ℝ) (hu : |u| ≤ 1) :
        |3 * max ((y.1 - z.1) * n.1 + (y.2 - z.2) * n.2 + ε) 0 * u| < d := by
      let q := max ((y.1 - z.1) * n.1 + (y.2 - z.2) * n.2 + ε) 0
      have hq0 : 0 ≤ q := le_max_right _ _
      have hq : q ≤ ε := max_le (by linarith [hs y hy]) hε.le
      change |3 * q * u| < d
      rw [abs_mul, abs_of_nonneg (by positivity : 0 ≤ 3 * q)]
      have hle := mul_le_mul_of_nonneg_left hu (show 0 ≤ 3 * q by positivity)
      linarith
    have hd₁ := (min_le_left _ _ : d ≤ min (p.1 - a) (a + 1 - p.1))
    have hd₂ := (min_le_right _ _ : d ≤ min (p.2 - a) (a + 1 - p.2))
    dsimp only
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro u hu
      have hh := (abs_lt.mp (hpert (1, u) ⟨⟨zero_le_one, le_rfl⟩, hu⟩ _ hn₁)).2
      linarith [hd₁.trans (min_le_right _ _)]
    · intro u hu
      have hh := (abs_lt.mp (hpert (0, u) ⟨⟨le_rfl, zero_le_one⟩, hu⟩ _ hn₁)).1
      linarith [hd₁.trans (min_le_left _ _)]
    · intro u hu
      have hh := (abs_lt.mp (hpert (u, 1) ⟨hu, ⟨zero_le_one, le_rfl⟩⟩ _ hn₂)).2
      linarith [hd₂.trans (min_le_right _ _)]
    · intro u hu
      have hh := (abs_lt.mp (hpert (u, 0) ⟨hu, ⟨le_rfl, zero_le_one⟩⟩ _ hn₂)).1
      linarith [hd₂.trans (min_le_left _ _)]
  refine ⟨hd, hnormal, hflux, ?_⟩
  intro v _ hv hexcl hMRZ
  let f : ℝ × ℝ → ℝ := fun y => v y - p.1 * y.1 - p.2 * y.2
  have hf : ContinuousOn f F06FormalEconLab.Ch2.unitClosedSquare :=
    (hv.sub (continuous_const.mul continuous_fst).continuousOn).sub
      (continuous_const.mul continuous_snd).continuousOn
  have hc : IsCompact F06FormalEconLab.Ch2.unitClosedSquare := isCompact_Icc.prod isCompact_Icc
  have hne : F06FormalEconLab.Ch2.unitClosedSquare.Nonempty :=
    ⟨(0, 0), ⟨⟨le_rfl, zero_le_one⟩, ⟨le_rfl, zero_le_one⟩⟩⟩
  obtain ⟨y₀, hy₀, hmin⟩ := hc.exists_isMinOn hne hf
  let c₀ := f y₀
  have hsupp : F06FormalEconLab.Ch2.IsSupportingAffine v c₀ p := by
    intro y hy
    have hle : c₀ ≤ f y := hmin hy
    dsimp [f] at hle
    linarith
  have hcontact : y₀ ∈ F06FormalEconLab.Ch2.affineContactSet v c₀ p :=
    ⟨hy₀, by dsimp [c₀, f]; ring⟩
  have hdisjoint : F06FormalEconLab.Ch2.affineContactSet v c₀ p ∩
      F06FormalEconLab.Ch2.unitBoundary = ∅ := by
    apply Set.eq_empty_iff_forall_notMem.mpr
    intro z hz
    obtain ⟨n, hn, hsupport⟩ := hnormal z hz.2
    have he : 0 < d / 6 := by positivity
    have he' : d / 6 < d / 3 := by linarith
    exact hexcl c₀ z n (d / 6) hsupp hz.2 hz.1 hn hsupport he he'
      (hflux z n (d / 6) hz.2 hn hsupport he he')
  have hyOpen : y₀ ∈ F06FormalEconLab.Ch2.unitOpenSquare := by
    by_contra hnot
    have hm : y₀ ∈ F06FormalEconLab.Ch2.affineContactSet v c₀ p ∩
        F06FormalEconLab.Ch2.unitBoundary := ⟨hcontact, hy₀, hnot⟩
    simp [hdisjoint] at hm
  refine ⟨c₀, hsupp, y₀, hyOpen, ?_⟩
  exact Set.eq_singleton_iff_unique_mem.mpr ⟨hcontact, fun _ hy =>
    hMRZ c₀ hsupp hdisjoint hy hcontact⟩

/-- 2. Ch. 4 §4.2 Eq. (2): positive-definite Hessian with `Δv = h₁₁ + h₂₂ = 3` satisfies
`det(D²v) ≤ 9/4`, inverse Jacobian lower bound `4/9 ≤ det(D²v)⁻¹`, and positive definite dual
Hessian `D²K = 3(D²v)⁻¹ - I` with `det(D²K) = 1`. -/
theorem hessian_det_bound_and_dual_monge_ampere
    {h₁₁ h₁₂ h₂₂ : ℝ}
    (hTr : h₁₁ + h₂₂ = 3) (hDetPos : 0 < hessianDet2D h₁₁ h₁₂ h₂₂) :
    let det := hessianDet2D h₁₁ h₁₂ h₂₂
    let k₁₁ := 3 * h₂₂ / det - 1
    let k₁₂ := -3 * h₁₂ / det
    let k₂₂ := 3 * h₁₁ / det - 1
    0 < h₁₁ ∧ 0 < h₂₂ ∧
    det ≤ 9 / 4 ∧
    4 / 9 ≤ 1 / det ∧
    0 < k₁₁ + k₂₂ ∧
    k₁₁ * k₂₂ - k₁₂ ^ 2 = 1 ∧
    ∀ x₁ x₂ : ℝ, (x₁, x₂) ≠ (0, 0) →
      0 < k₁₁ * x₁ ^ 2 + 2 * k₁₂ * x₁ * x₂ + k₂₂ * x₂ ^ 2 := by
  dsimp only
  set det := hessianDet2D h₁₁ h₁₂ h₂₂
  have hd : det = h₁₁ * h₂₂ - h₁₂ ^ 2 := rfl
  have hprod : 0 < h₁₁ * h₂₂ := by nlinarith [sq_nonneg h₁₂]
  have h11 : 0 < h₁₁ := by
    by_contra! h
    exact (not_lt_of_ge (mul_nonpos_of_nonpos_of_nonneg h (by linarith))) hprod
  have h22 : 0 < h₂₂ := pos_of_mul_pos_right hprod h11.le
  have hb : det ≤ 9 / 4 := by
    nlinarith [sq_nonneg (h₁₁ - h₂₂), congrArg (fun x : ℝ => x ^ 2) hTr]
  have hkSelf (u w : ℝ) (ht : u + w = 3) (hu : 0 < u) (he : det = u * w - h₁₂ ^ 2) :
      0 < 3 * u / det - 1 := by
    rw [sub_pos, lt_div_iff₀ hDetPos]
    nlinarith [sq_pos_of_pos hu, sq_nonneg h₁₂, congrArg (fun x : ℝ => u * x) ht]
  set k₁₁ := 3 * h₂₂ / det - 1
  set k₁₂ := -3 * h₁₂ / det
  set k₂₂ := 3 * h₁₁ / det - 1
  have hk11 : 0 < k₁₁ := hkSelf h₂₂ h₁₁ (by linarith) h22 (by rw [hd, mul_comm h₂₂])
  have hk22 : 0 < k₂₂ := hkSelf h₁₁ h₂₂ hTr h11 hd
  have hk : k₁₁ * k₂₂ - k₁₂ ^ 2 = 1 := by
    dsimp [k₁₁, k₁₂, k₂₂]
    field_simp [hDetPos.ne']
    linear_combination 9 * (-hd) - 3 * det * hTr
  refine ⟨h11, h22, hb, (le_div_iff₀ hDetPos).2 (by linarith), add_pos hk11 hk22, hk, ?_⟩
  intro x₁ x₂ hx
  refine pos_of_mul_pos_right (a := k₁₁) ?_ hk11.le
  have he : k₁₁ * (k₁₁ * x₁ ^ 2 + 2 * k₁₂ * x₁ * x₂ + k₂₂ * x₂ ^ 2) =
      (k₁₁ * x₁ + k₁₂ * x₂) ^ 2 + x₂ ^ 2 := by
    linear_combination x₂ ^ 2 * hk
  rw [he]
  by_cases hx₂ : x₂ = 0
  · have hx₁ : x₁ ≠ 0 := fun h => hx (Prod.ext h hx₂)
    simp only [hx₂, mul_zero, add_zero, zero_pow (by decide : 2 ≠ 0)]
    exact sq_pos_of_ne_zero (mul_ne_zero hk11.ne' hx₁)
  · exact add_pos_of_nonneg_of_pos (sq_nonneg _) (sq_pos_of_ne_zero hx₂)

/-- 3. Ch. 4 §4.3: interior slopes `0 ≤ p₁ < a+1`, `0 ≤ p₂ < a+1` force strictly negative outward fluxes
on the east edge (`(1, 0)`), north edge (`(0, 1)`), and northeast vertex (`(1, 1)/√2`), persisting under `3ε` perturbation. -/
theorem no_paid_leaf_hits_upper_edges_or_ne_corner
    {a : ℝ} {p : ℝ × ℝ}
    (hp₁0 : 0 ≤ p.1) (hp₁1 : p.1 < a + 1)
    (hp₂0 : 0 ≤ p.2) (hp₂1 : p.2 < a + 1) :
    p.1 - (a + 1) < 0 ∧
    p.2 - (a + 1) < 0 ∧
    ((p.1 - (a + 1)) + (p.2 - (a + 1))) / Real.sqrt 2 < 0 ∧
    ∀ (ε : ℝ) (n : ℝ × ℝ),
      0 < ε → ε < min (a + 1 - p.1) (a + 1 - p.2) / 3 →
      n.1 ^ 2 + n.2 ^ 2 = 1 →
      (p.1 + 3 * ε * n.1) - (a + 1) < 0 ∧
      (p.2 + 3 * ε * n.2) - (a + 1) < 0 ∧
      (((p.1 + 3 * ε * n.1) - (a + 1)) + ((p.2 + 3 * ε * n.2) - (a + 1))) / Real.sqrt 2 < 0 := by
  have hp₁ : p.1 ∈ Set.Ico 0 (a + 1) := ⟨hp₁0, hp₁1⟩
  have hp₂ : p.2 ∈ Set.Ico 0 (a + 1) := ⟨hp₂0, hp₂1⟩
  have hs : 0 < Real.sqrt 2 := Real.sqrt_pos.2 (by norm_num)
  have hflux₁ := sub_neg.mpr hp₁.2
  have hflux₂ := sub_neg.mpr hp₂.2
  refine ⟨hflux₁, hflux₂, div_neg_of_neg_of_pos (add_neg hflux₁ hflux₂) hs, ?_⟩
  intro ε n hε hb hn
  have h₁ : n.1 ≤ 1 := by nlinarith [sq_nonneg n.2]
  have h₂ : n.2 ≤ 1 := by nlinarith [sq_nonneg n.1]
  have h₁' := mul_le_mul_of_nonneg_left h₁ (show 0 ≤ 3 * ε by positivity)
  have h₂' := mul_le_mul_of_nonneg_left h₂ (show 0 ≤ 3 * ε by positivity)
  have hb' : ε * 3 < min (a + 1 - p.1) (a + 1 - p.2) :=
    (lt_div_iff₀ (by norm_num : (0 : ℝ) < 3)).1 hb
  have hb₁ := hb'.trans_le (min_le_left _ _)
  have hb₂ := hb'.trans_le (min_le_right _ _)
  exact ⟨by linarith, by linarith, div_neg_of_neg_of_pos (by linarith) hs⟩

/-- 4. Ch. 4 §4.5 paragraph 1: coordinatewise nondecreasing convex `U` on `[0, 1]²` with `U(0) = 0`
has subgradients bounded by `(U(2t, 2t)/t)` for `t = max x₁ x₂ ∈ (0, 1/2)`; hence `U(t,t)/t → 0+`
forces uniform interior gradient decay `∇U(x) → (0, 0)` near the corner `(0, 0)`. -/
theorem ne_vertex_uniform_gradient_limit
    {U : ℝ × ℝ → ℝ}
    (hZero : U (0, 0) = 0)
    (hMono : ∀ x ∈ F06FormalEconLab.Ch2.unitClosedSquare,
      ∀ y ∈ F06FormalEconLab.Ch2.unitClosedSquare,
      x.1 ≤ y.1 → x.2 ≤ y.2 → U x ≤ U y) :
    (∀ x ∈ Set.Ioo (0 : ℝ) (1 / 2) ×ˢ Set.Ioo (0 : ℝ) (1 / 2),
      ∀ p : ℝ × ℝ, F06FormalEconLab.Ch4_4.IsSubgrad2D F06FormalEconLab.Ch2.unitClosedSquare U x p →
      let t := max x.1 x.2
      0 < t ∧ t < 1 / 2 ∧
      0 ≤ p.1 ∧ p.1 ≤ U (2 * t, 2 * t) / t ∧
      0 ≤ p.2 ∧ p.2 ≤ U (2 * t, 2 * t) / t) ∧
    (Filter.Tendsto (fun t : ℝ => U (t, t) / t) (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) →
      ∀ ε : ℝ, 0 < ε → ∃ δ ∈ Set.Ioo (0 : ℝ) (1 / 2),
        ∀ x ∈ Set.Ioo (0 : ℝ) δ ×ˢ Set.Ioo (0 : ℝ) δ,
        ∀ p : ℝ × ℝ, F06FormalEconLab.Ch4_4.IsSubgrad2D F06FormalEconLab.Ch2.unitClosedSquare U x p →
          0 ≤ p.1 ∧ p.1 < ε ∧ 0 ≤ p.2 ∧ p.2 < ε) := by
  have hgrad (x : ℝ × ℝ) (hx : x ∈ Set.Ioo (0 : ℝ) (1 / 2) ×ˢ Set.Ioo (0 : ℝ) (1 / 2))
      (p : ℝ × ℝ) (hp : F06FormalEconLab.Ch4_4.IsSubgrad2D
        F06FormalEconLab.Ch2.unitClosedSquare U x p) :
      let t := max x.1 x.2
      0 < t ∧ t < 1 / 2 ∧ 0 ≤ p.1 ∧ p.1 ≤ U (2 * t, 2 * t) / t ∧
        0 ≤ p.2 ∧ p.2 ≤ U (2 * t, 2 * t) / t := by
    rcases hx with ⟨⟨hx₁, hx₁'⟩, ⟨hx₂, hx₂'⟩⟩
    let t := max x.1 x.2
    have ht₁ : x.1 ≤ t := le_max_left _ _
    have ht₂ : x.2 ≤ t := le_max_right _ _
    have ht0 : 0 < t := hx₁.trans_le ht₁
    have ht : t < 1 / 2 := max_lt hx₁' hx₂'
    have hmem (u w : ℝ) (hu0 : 0 ≤ u) (hu1 : u ≤ 1) (hw0 : 0 ≤ w) (hw1 : w ≤ 1) :
        (u, w) ∈ F06FormalEconLab.Ch2.unitClosedSquare := ⟨⟨hu0, hu1⟩, ⟨hw0, hw1⟩⟩
    have hz := hmem 0 0 le_rfl zero_le_one le_rfl zero_le_one
    have hUx : 0 ≤ U x := by
      rw [← hZero]
      exact hMono _ hz x hp.1 hx₁.le hx₂.le
    have ha := hmem 0 x.2 le_rfl zero_le_one hx₂.le (by linarith)
    have hb := hmem x.1 0 hx₁.le (by linarith) le_rfl zero_le_one
    have ha' := (hp.2 _ ha).trans (hMono _ ha x hp.1 hx₁.le le_rfl)
    have hb' := (hp.2 _ hb).trans (hMono _ hb x hp.1 le_rfl hx₂.le)
    have hp₁ : 0 ≤ p.1 := by
      by_contra! h
      have hm := mul_neg_of_neg_of_pos h hx₁
      change U x + p.1 * (0 - x.1) + p.2 * (x.2 - x.2) ≤ U x at ha'
      nlinarith
    have hp₂ : 0 ≤ p.2 := by
      by_contra! h
      have hm := mul_neg_of_neg_of_pos h hx₂
      change U x + p.1 * (x.1 - x.1) + p.2 * (0 - x.2) ≤ U x at hb'
      nlinarith
    have hc := hmem (2 * t) x.2 (by linarith) (by linarith) hx₂.le (by linarith)
    have hd := hmem x.1 (2 * t) hx₁.le (by linarith) (by linarith) (by linarith)
    have hdiag := hmem (2 * t) (2 * t) (by linarith) (by linarith) (by linarith) (by linarith)
    have hc' := (hp.2 _ hc).trans (hMono _ hc _ hdiag le_rfl (by linarith))
    have hd' := (hp.2 _ hd).trans (hMono _ hd _ hdiag (by linarith) le_rfl)
    change U x + p.1 * (2 * t - x.1) + p.2 * (x.2 - x.2) ≤ U (2 * t, 2 * t) at hc'
    change U x + p.1 * (x.1 - x.1) + p.2 * (2 * t - x.2) ≤ U (2 * t, 2 * t) at hd'
    refine ⟨ht0, ht, hp₁, (le_div_iff₀ ht0).2 ?_, hp₂, (le_div_iff₀ ht0).2 ?_⟩
    · nlinarith [mul_nonneg hp₁ (sub_nonneg.mpr ht₁)]
    · nlinarith [mul_nonneg hp₂ (sub_nonneg.mpr ht₂)]
  refine ⟨hgrad, ?_⟩
  intro hlim ε hε
  obtain ⟨η, hη, heta⟩ := Metric.tendsto_nhdsWithin_nhds.mp hlim (ε / 2) (by positivity)
  let δ : ℝ := min (1 / 4) (η / 2)
  have hδ0 : 0 < δ := lt_min (by norm_num) (by positivity)
  have hδ1 : δ < 1 / 2 := (min_le_left _ _).trans_lt (by norm_num)
  refine ⟨δ, ⟨hδ0, hδ1⟩, ?_⟩
  intro x hx p hp
  have hx' : x ∈ Set.Ioo (0 : ℝ) (1 / 2) ×ˢ Set.Ioo (0 : ℝ) (1 / 2) :=
    ⟨⟨hx.1.1, hx.1.2.trans hδ1⟩, ⟨hx.2.1, hx.2.2.trans hδ1⟩⟩
  obtain ⟨ht0, _, hp₁, hb₁, hp₂, hb₂⟩ := hgrad x hx' p hp
  let t := max x.1 x.2
  have ht : t < δ := max_lt hx.1.2 hx.2.2
  have hdist : dist (2 * t) 0 < η := by
    rw [Real.dist_eq, sub_zero, abs_of_pos (by linarith : 0 < 2 * t)]
    have hδ : δ ≤ η / 2 := min_le_right _ _
    linarith
  have htpos : 0 < t := ht0
  have hsmall := heta (Set.mem_Ioi.mpr (mul_pos (by norm_num) htpos)) hdist
  rw [Real.dist_eq, sub_zero] at hsmall
  have hquot : U (2 * t, 2 * t) / t = 2 * (U (2 * t, 2 * t) / (2 * t)) := by
    field_simp [show t ≠ 0 from ne_of_gt ht0]
  have hlast : U (2 * t, 2 * t) / t < ε := by
    rw [hquot]
    linarith [(abs_lt.mp hsmall).2]
  exact ⟨hp₁, hb₁.trans_lt hlast, hp₂, hb₂.trans_lt hlast⟩

/-- 5. Ch. 4 §4.5 Eqs. (5)–(6): for symmetric Hessian components `(h₁₁, h₁₂, h₂₂)` with trace `3`,
eigenvalues `3/2 ± √((h₁₁ - 3/2)² + h₁₂²)` lie in `[0, 3]` iff `√(tracelessModSq h₁₁ h₁₂) ≤ 3/2`;
whenever `f(y₁ - 1 + i(y₂ - 1)) = (h₁₁ y - 3/2) - i h₁₂ y` is holomorphic on `ball 0 R` with
`f 0 = f' 0 = 0` and eigenvalues in `[0, 3]`, Mathlib `Complex.schwarz_aux` proves
`λmin(y) ≥ (3/2)(1 - 4((y₁ - 1)² + (y₂ - 1)²))` for `1/2 ≤ R` throughout `neQuarterDisk (1/2)`. -/
theorem traceless_hessian_schwarz_lemma_and_eigenvalue_bound :
    (∀ h₁₁ h₁₂ h₂₂ : ℝ, h₁₁ + h₂₂ = 3 →
      let r := Real.sqrt (tracelessModSq h₁₁ h₁₂)
      let lamMin := 3 / 2 - r
      let lamMax := 3 / 2 + r
      lamMin * lamMax = hessianDet2D h₁₁ h₁₂ h₂₂ ∧
      lamMin + lamMax = 3 ∧
      ((0 ≤ lamMin ∧ lamMax ≤ 3) ↔ r ≤ 3 / 2)) ∧
    (∀ {R : ℝ} {h₁₁ h₁₂ h₂₂ : ℝ × ℝ → ℝ} {f : ℂ → ℂ},
      0 < R →
      DifferentiableOn ℂ f (Metric.ball (0 : ℂ) R) →
      f 0 = 0 → deriv f 0 = 0 →
      (∀ z ∈ Metric.ball (0 : ℂ) R,
        let y : ℝ × ℝ := (1 + z.re, 1 + z.im)
        h₁₁ y + h₂₂ y = 3 ∧
        f z = ⟨h₁₁ y - 3 / 2, -h₁₂ y⟩ ∧
        0 ≤ 3 / 2 - Real.sqrt (tracelessModSq (h₁₁ y) (h₁₂ y)) ∧
        3 / 2 + Real.sqrt (tracelessModSq (h₁₁ y) (h₁₂ y)) ≤ 3) →
      (∀ z ∈ Metric.ball (0 : ℂ) R, ‖f z‖ ≤ (3 / 2) * (‖z‖ / R) ^ 2) ∧
      (∀ y ∈ neQuarterDisk R,
        (3 / 2) * (1 - ((y.1 - 1) ^ 2 + (y.2 - 1) ^ 2) / R ^ 2) ≤
          3 / 2 - Real.sqrt (tracelessModSq (h₁₁ y) (h₁₂ y))) ∧
      (1 / 2 ≤ R → ∀ y ∈ neQuarterDisk (1 / 2),
        (3 / 2) * (1 - 4 * ((y.1 - 1) ^ 2 + (y.2 - 1) ^ 2)) ≤
          3 / 2 - Real.sqrt (tracelessModSq (h₁₁ y) (h₁₂ y)))) := by
  constructor
  · intro h₁₁ h₁₂ h₂₂ htr
    dsimp
    have hs := Real.sq_sqrt (show 0 ≤ tracelessModSq h₁₁ h₁₂ by
      unfold tracelessModSq
      positivity)
    refine ⟨?_, by ring, ?_⟩
    · unfold tracelessModSq at hs ⊢
      unfold hessianDet2D
      nlinarith [congrArg (fun x : ℝ => h₁₁ * x) htr]
    · constructor
      · intro h
        linarith [h.1]
      · intro h
        constructor <;> linarith
  · intro R h₁₁ h₁₂ h₂₂ f hR hf hf0 hf' h
    have hn (z : ℂ) (hz : z ∈ Metric.ball (0 : ℂ) R) :
        ‖f z‖ = Real.sqrt (tracelessModSq (h₁₁ (1 + z.re, 1 + z.im))
          (h₁₂ (1 + z.re, 1 + z.im))) := by
      rw [(h z hz).2.1, Complex.norm_def, Complex.normSq_apply, tracelessModSq]
      congr 1
      ring
    have hb (z : ℂ) (hz : z ∈ Metric.ball (0 : ℂ) R) : ‖f z‖ ≤ 3 / 2 := by
      rw [hn z hz]
      linarith [(h z hz).2.2.1]
    have hs : ∀ z ∈ Metric.ball (0 : ℂ) R, ‖f z‖ ≤ (3 / 2) * (‖z‖ / R) ^ 2 := by
      have hd := hf.differentiableAt (Metric.ball_mem_nhds (0 : ℂ) hR)
      have hd' : HasDerivAt f (deriv f 0) 0 := hd.hasDerivAt
      rw [hf'] at hd'
      have ho := hd'.isLittleO
      have ho' : Asymptotics.IsLittleO (nhds (0 : ℂ)) (fun z => f z - f 0)
          (fun z => ‖z - 0‖ ^ 1) := by
        simpa using ho.norm_right
      have hm : Set.MapsTo f (Metric.ball (0 : ℂ) R) (Metric.closedBall (f 0) (3 / 2)) := by
        intro z hz
        simpa [Metric.mem_closedBall, hf0] using hb z hz
      intro z hz
      simpa [hf0] using Complex.dist_le_mul_div_pow_of_mapsTo_ball_of_isLittleO hf hm ho' hz
    have hquarter (y : ℝ × ℝ) (hy : y ∈ neQuarterDisk R) :
        (3 / 2) * (1 - ((y.1 - 1) ^ 2 + (y.2 - 1) ^ 2) / R ^ 2) ≤
          3 / 2 - Real.sqrt (tracelessModSq (h₁₁ y) (h₁₂ y)) := by
      let z : ℂ := ⟨y.1 - 1, y.2 - 1⟩
      have hnz : ‖z‖ ^ 2 = (y.1 - 1) ^ 2 + (y.2 - 1) ^ 2 := by
        rw [Complex.norm_def, Real.sq_sqrt (Complex.normSq_nonneg _), Complex.normSq_apply]
        change (y.1 - 1) * (y.1 - 1) + (y.2 - 1) * (y.2 - 1) = _
        ring
      have hdist : (y.1 - 1) ^ 2 + (y.2 - 1) ^ 2 < R ^ 2 := hy.2
      have hz : z ∈ Metric.ball (0 : ℂ) R := by
        rw [Metric.mem_ball, dist_zero_right]
        by_contra! hbad
        exact (not_lt_of_ge (pow_le_pow_left₀ hR.le hbad 2)) (hnz ▸ hdist)
      have hyz : (1 + z.re, 1 + z.im) = y :=
        Prod.ext (by change 1 + (y.1 - 1) = y.1; ring)
          (by change 1 + (y.2 - 1) = y.2; ring)
      have hsz := hs z hz
      rw [hn z hz, hyz, div_pow, hnz] at hsz
      linarith
    refine ⟨hs, hquarter, ?_⟩
    · intro hhalf y hy
      have hr : (1 / 2 : ℝ) ^ 2 ≤ R ^ 2 :=
        pow_le_pow_left₀ (by norm_num) hhalf 2
      have hyR : y ∈ neQuarterDisk R := ⟨hy.1, hy.2.trans_le hr⟩
      have hq := hquarter y hyR
      have hd : 0 ≤ (y.1 - 1) ^ 2 + (y.2 - 1) ^ 2 := by positivity
      have hd' : ((y.1 - 1) ^ 2 + (y.2 - 1) ^ 2) / R ^ 2 ≤
          4 * ((y.1 - 1) ^ 2 + (y.2 - 1) ^ 2) := by
        apply (div_le_iff₀ (by positivity : 0 < R ^ 2)).2
        nlinarith [mul_nonneg hd (sub_nonneg.mpr hr)]
      linarith

/-- 6. Ch. 4 §4.5 radial continuation radius `R ≥ 1/2`: integrating radial derivative bounds
`|γᵢ'(t)| ≤ 3/2 + (3/2)(t/R)²` from `γᵢ(0) = a + 1` proves `|γᵢ(r) - (a + 1)| ≤ 3r/2 + r³/(2R²) ≤ 2R < 1`
for all `r ≤ R < 1/2`, securing the uniform margin `1 - 2R > 0` above `a` that forces `RMax ≥ 1/2`. -/
theorem ne_quarter_disk_continuation_radius_ge_half :
    (∀ R r : ℝ, 0 < R → 0 ≤ r →
      (∫ t in (0 : ℝ)..r, (3 / 2 + (3 / 2) * (t / R) ^ 2)) = 3 * r / 2 + r ^ 3 / (2 * R ^ 2)) ∧
    (∀ R r : ℝ, 0 < R → R < 1 / 2 → 0 ≤ r → r ≤ R →
      3 * r / 2 + r ^ 3 / (2 * R ^ 2) ≤ 2 * R ∧ 2 * R < 1) ∧
    (∀ (a R r : ℝ) (γ₁ γ₂ γ₁' γ₂' : ℝ → ℝ),
      0 < R → R < 1 / 2 → 0 ≤ r → r ≤ R →
      γ₁ 0 = a + 1 → γ₂ 0 = a + 1 →
      (γ₁ r - γ₁ 0 = ∫ t in (0 : ℝ)..r, γ₁' t) →
      (γ₂ r - γ₂ 0 = ∫ t in (0 : ℝ)..r, γ₂' t) →
      IntervalIntegrable γ₁' volume 0 r →
      IntervalIntegrable γ₂' volume 0 r →
      (∀ t ∈ Set.Icc (0 : ℝ) r,
        |γ₁' t| ≤ 3 / 2 + (3 / 2) * (t / R) ^ 2 ∧ |γ₂' t| ≤ 3 / 2 + (3 / 2) * (t / R) ^ 2) →
      |γ₁ r - (a + 1)| ≤ 3 * r / 2 + r ^ 3 / (2 * R ^ 2) ∧
      |γ₂ r - (a + 1)| ≤ 3 * r / 2 + r ^ 3 / (2 * R ^ 2) ∧
      a + (1 - 2 * R) ≤ γ₁ r ∧ a + (1 - 2 * R) ≤ γ₂ r ∧ 0 < 1 - 2 * R) ∧
    (∀ P : ℝ → Prop,
      (∀ r s : ℝ, 0 < r → r ≤ s → P s → P r) →
      (∃ R₀ ∈ Set.Ioo (0 : ℝ) 1, P R₀) →
      (∀ R ∈ Set.Ioo (0 : ℝ) (1 / 2), (∀ r ∈ Set.Ioo (0 : ℝ) R, P r) →
        (∃ δ : ℝ, 0 < δ ∧ δ ≤ 1 - 2 * R) → ∃ R' ∈ Set.Ioo R 1, P R') →
      1 / 2 ≤ sSup {R ∈ Set.Icc (0 : ℝ) 1 | P R} ∧
      ∀ r ∈ Set.Ioo (0 : ℝ) (1 / 2), P r) := by
  have hInt (R r : ℝ) :
      IntervalIntegrable (fun t : ℝ => 3 / 2 + (3 / 2) * (t / R) ^ 2) volume 0 r :=
    (show Continuous (fun t : ℝ => 3 / 2 + (3 / 2) * (t / R) ^ 2) by
      fun_prop).intervalIntegrable 0 r
  have hFTC (R r : ℝ) (hR : 0 < R) :
      (∫ t in (0 : ℝ)..r, (3 / 2 + (3 / 2) * (t / R) ^ 2)) =
        3 * r / 2 + r ^ 3 / (2 * R ^ 2) := by
    have hd (t : ℝ) : HasDerivAt (fun t : ℝ => 3 * t / 2 + t ^ 3 / (2 * R ^ 2))
        (3 / 2 + (3 / 2) * (t / R) ^ 2) t := by
      convert ((((hasDerivAt_id t).const_mul 3).div_const 2).add
        (((hasDerivAt_id t).pow 3).div_const (2 * R ^ 2))) using 1
      · rfl
      · norm_num [id]
        field_simp [hR.ne']
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => hd t) (hInt R r)]
    simp
  have hpoly (R r : ℝ) (hR : 0 < R) (hr : 0 ≤ r) (hrR : r ≤ R) :
      3 * r / 2 + r ^ 3 / (2 * R ^ 2) ≤ 2 * R := by
    have hp := pow_le_pow_left₀ hr hrR 3
    have hb : r ^ 3 / (2 * R ^ 2) ≤ R / 2 := by
      apply (div_le_iff₀ (by positivity : 0 < 2 * R ^ 2)).2
      nlinarith
    linarith
  refine ⟨fun R r hR _ => hFTC R r hR, ?_, ?_, ?_⟩
  · intro R r hR hhalf hr hrR
    exact ⟨hpoly R r hR hr hrR, by linarith⟩
  · intro a R r γ₁ γ₂ γ₁' γ₂' hR hhalf hr hrR h₁ h₂ hft₁ hft₂ hi₁ hi₂ hb
    have hbound (γ γ' : ℝ → ℝ) (h0 : γ 0 = a + 1)
        (hft : γ r - γ 0 = (∫ t in (0 : ℝ)..r, γ' t))
        (hi : IntervalIntegrable γ' volume 0 r)
        (h : ∀ t ∈ Set.Icc (0 : ℝ) r, |γ' t| ≤ 3 / 2 + (3 / 2) * (t / R) ^ 2) :
        |γ r - (a + 1)| ≤ 3 * r / 2 + r ^ 3 / (2 * R ^ 2) := by
      rw [← h0, hft, ← hFTC R r hR]
      calc
        |(∫ t in (0 : ℝ)..r, γ' t)| ≤ (∫ t in (0 : ℝ)..r, |γ' t|) :=
          intervalIntegral.abs_integral_le_integral_abs hr
        _ ≤ _ := intervalIntegral.integral_mono_on hr hi.abs (hInt R r) h
    have hleft := hbound γ₁ γ₁' h₁ hft₁ hi₁ (fun t ht => (hb t ht).1)
    have hright := hbound γ₂ γ₂' h₂ hft₂ hi₂ (fun t ht => (hb t ht).2)
    have hp := hpoly R r hR hr hrR
    exact ⟨hleft, hright, by linarith [(abs_le.mp (hleft.trans hp)).1],
      by linarith [(abs_le.mp (hright.trans hp)).1], by linarith⟩
  · intro P hdown hstart hext
    let E := {R ∈ Set.Icc (0 : ℝ) 1 | P R}
    have hb : BddAbove E := ⟨1, fun _ hr => hr.1.2⟩
    obtain ⟨R₀, hR₀, hP₀⟩ := hstart
    have hmem : R₀ ∈ E := ⟨⟨hR₀.1.le, hR₀.2.le⟩, hP₀⟩
    have hbelow (r : ℝ) (hr : 0 < r) (hrs : r < sSup E) : P r := by
      obtain ⟨s, hs, hrs'⟩ := exists_lt_of_lt_csSup ⟨R₀, hmem⟩ hrs
      exact hdown r s hr hrs'.le hs.2
    have hsup : (1 / 2 : ℝ) ≤ sSup E := by
      by_contra! hlt
      have hpos := hR₀.1.trans_le (le_csSup hb hmem)
      obtain ⟨R', hR', hP'⟩ := hext (sSup E) ⟨hpos, hlt⟩
        (fun r hr => hbelow r hr.1 hr.2) ⟨1 - 2 * sSup E, by linarith, le_rfl⟩
      exact hR'.1.not_ge (le_csSup hb (show R' ∈ E from ⟨⟨
        (hpos.trans hR'.1).le, hR'.2.le⟩, hP'⟩))
    exact ⟨hsup, fun r hr => hbelow r hr.1 (hr.2.trans_le hsup)⟩

/-- 7. Ch. 4 §4.6 exact diagonal quarter-disk integral: `∫_{1-L}^1 (3/2)(1 - 8(1-t)²) dt = L` for `L = 1/(2√2)`
with `0 < L < 1/2` and `S/2 < 1 - L` for every `0 < S ≤ √(2/3)`. -/
theorem ne_quarter_disk_diagonal_eigenvalue_integral :
    (∫ t in (1 - ch4UpperBoundL)..1, (3 / 2 : ℝ) * (1 - 8 * (1 - t) ^ 2)) = ch4UpperBoundL ∧
    0 < ch4UpperBoundL ∧
    ch4UpperBoundL < 1 / 2 ∧
    ∀ S : ℝ, 0 < S → S ≤ Real.sqrt (2 / 3) → S / 2 < 1 - ch4UpperBoundL := by
  have hs := Real.sq_sqrt (show (0 : ℝ) ≤ 2 by norm_num)
  have hs0 : 0 < Real.sqrt 2 := by positivity
  have hL0 : 0 < ch4UpperBoundL := by unfold ch4UpperBoundL; positivity
  have hLsq : ch4UpperBoundL ^ 2 = 1 / 8 := by
    unfold ch4UpperBoundL
    rw [div_pow, mul_pow, hs]
    norm_num
  have hL : ch4UpperBoundL < 1 / 2 := by nlinarith
  refine ⟨?_, hL0, hL, ?_⟩
  · have hd (t : ℝ) :
        HasDerivAt (fun t : ℝ => (3 / 2) * t + 4 * (1 - t) ^ 3)
          ((3 / 2) * (1 - 8 * (1 - t) ^ 2)) t := by
      convert (((hasDerivAt_id t).const_mul (3 / 2)).add
        ((((hasDerivAt_id t).const_sub 1).pow 3).const_mul 4)) using 1
      · rfl
      · norm_num [id]
        ring
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => hd t)
      ((show Continuous (fun t : ℝ => (3 / 2) * (1 - 8 * (1 - t) ^ 2)) by
        fun_prop).intervalIntegrable (1 - ch4UpperBoundL) 1)]
    linear_combination -4 * ch4UpperBoundL * hLsq
  · intro S hS0 hS
    have hroot := Real.sq_sqrt (show (0 : ℝ) ≤ 2 / 3 by norm_num)
    have hs1 : Real.sqrt (2 / 3) < 1 := by nlinarith [Real.sqrt_nonneg (2 / 3 : ℝ)]
    linarith [hS.trans_lt hs1]

/-- 8. Ch. 4 §4.6 Eq. (7) upper onset bound: integrating diagonal derivative `g'` from `S/2` to `1` with
`g'' ≤ 6` on `[S/2, 1-L]` and `g''(t) ≤ 6 - 2 · (3/2)(1 - 8(1-t)²)` on `[1-L, 1]` directly yields
`a_* + 1 ≤ 3(1 - S/2) - L`, forcing `ch4LowerBoundS ≤ S` and `a_* = κ(S) ≤ √((2 - 1/(2√2))² - 3/2) < 1.100358`. -/
theorem ch4_onset_upper_bound_from_ne_disk
    {S aStar : ℝ} {g' g'' : ℝ → ℝ}
    (hS0 : 0 < S) (hS1 : S ≤ Real.sqrt (2 / 3))
    (ha : aStar = F06FormalEconLab.Ch2.kappa S)
    (hFTC : g' 1 - g' (S / 2) = ∫ t in (S / 2)..1, g'' t)
    (hg'' : IntervalIntegrable g'' volume (S / 2) 1)
    (hStart : g' (S / 2) ≤ 0)
    (hEnd : g' 1 = 2 * (aStar + 1))
    (hBound₁ : ∀ t ∈ Set.Icc (S / 2) (1 - ch4UpperBoundL), g'' t ≤ 6)
    (hBound₂ : ∀ t ∈ Set.Icc (1 - ch4UpperBoundL) 1,
      g'' t ≤ 6 - 2 * ((3 / 2 : ℝ) * (1 - 8 * (1 - t) ^ 2))) :
    aStar + 1 ≤
      3 * (1 - S / 2) - (∫ t in (1 - ch4UpperBoundL)..1, (3 / 2 : ℝ) * (1 - 8 * (1 - t) ^ 2)) ∧
    ch4LowerBoundS ≤ S ∧
    aStar ≤ ch4UpperBoundA ∧
    F06FormalEconLab.Ch2.kappa ch4LowerBoundS = ch4UpperBoundA ∧
    (364059 / 1000000 : ℝ) < ch4LowerBoundS ∧
    ch4UpperBoundA < (1100358 / 1000000 : ℝ) := by
  obtain ⟨hφ, hL0, hLhalf, hsplit⟩ := ne_quarter_disk_diagonal_eigenvalue_integral
  let m := 1 - ch4UpperBoundL
  let φ : ℝ → ℝ := fun t => (3 / 2) * (1 - 8 * (1 - t) ^ 2)
  have hm : S / 2 ≤ m := (hsplit S hS0 hS1).le
  have hm1 : m ≤ 1 := by dsimp [m]; linarith
  have hi₁ : IntervalIntegrable g'' volume (S / 2) m := hg''.mono_set (by
    rw [Set.uIcc_of_le hm, Set.uIcc_of_le (hm.trans hm1)]
    exact Set.Icc_subset_Icc le_rfl hm1)
  have hi₂ : IntervalIntegrable g'' volume m 1 := hg''.mono_set (by
    rw [Set.uIcc_of_le hm1, Set.uIcc_of_le (hm.trans hm1)]
    exact Set.Icc_subset_Icc hm le_rfl)
  have hφi : IntervalIntegrable φ volume m 1 :=
    (show Continuous φ by dsimp [φ]; fun_prop).intervalIntegrable m 1
  have h₁ := intervalIntegral.integral_mono_on hm hi₁
    (intervalIntegrable_const (c := (6 : ℝ))) hBound₁
  rw [intervalIntegral.integral_const] at h₁
  have h₂ := intervalIntegral.integral_mono_on hm1 hi₂
    (intervalIntegrable_const.sub (hφi.const_mul 2)) hBound₂
  rw [intervalIntegral.integral_sub intervalIntegrable_const (hφi.const_mul 2),
    intervalIntegral.integral_const, intervalIntegral.integral_const_mul] at h₂
  change (∫ t in m..1, φ t) = ch4UpperBoundL at hφ
  rw [hφ] at h₂
  rw [← intervalIntegral.integral_add_adjacent_intervals hi₁ hi₂, hEnd] at hFTC
  dsimp [m] at h₁ h₂
  have hmain : aStar + 1 ≤ 3 * (1 - S / 2) - ch4UpperBoundL := by linarith
  have hLsq : ch4UpperBoundL ^ 2 = 1 / 8 := by
    unfold ch4UpperBoundL
    rw [div_pow, mul_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
    norm_num
  let B := 2 - ch4UpperBoundL
  have hB : 3 / 2 < B := by dsimp [B]; linarith
  have hrad : 0 ≤ B ^ 2 - 3 / 2 := by nlinarith
  let A := ch4UpperBoundA
  have hA0 : 0 ≤ A := Real.sqrt_nonneg _
  have hAsq : A ^ 2 = B ^ 2 - 3 / 2 := Real.sq_sqrt hrad
  have hroot : Real.sqrt (4 * B ^ 2 - 6) = 2 * A := by
    rw [show 4 * B ^ 2 - 6 = (2 * A) ^ 2 by linarith [hAsq]]
    exact Real.sqrt_sq (by positivity)
  have hLow : ch4LowerBoundS = (2 * B - 2 * A) / 3 := by
    unfold ch4LowerBoundS
    change (2 * B - Real.sqrt (4 * B ^ 2 - 6)) / 3 = _
    rw [hroot]
  have hAB : A < B := by nlinarith
  have hLow0 : 0 < ch4LowerBoundS := by rw [hLow]; linarith
  have hquadratic : 3 * S ^ 2 - 4 * B * S + 2 ≤ 0 := by
    rw [ha, F06FormalEconLab.Ch2.kappa] at hmain
    have hh : 1 / (2 * S) ≤ B - 3 * S / 4 := by dsimp [B]; linarith
    have hh' := (div_le_iff₀ (by positivity : 0 < 2 * S)).1 hh
    nlinarith
  have hSbound : ch4LowerBoundS ≤ S := by
    rw [hLow]
    by_contra! hbad
    have hpos : 2 * A < 2 * B - 3 * S := by linarith
    have hh := pow_lt_pow_left₀ hpos (show 0 ≤ 2 * A by positivity) (by decide : 2 ≠ 0)
    nlinarith
  have hk : F06FormalEconLab.Ch2.kappa ch4LowerBoundS = A := by
    unfold F06FormalEconLab.Ch2.kappa
    field_simp [hLow0.ne']
    rw [hLow]
    nlinarith
  have haBound : aStar ≤ A := by
    rw [ha, ← hk]
    unfold F06FormalEconLab.Ch2.kappa
    have hr := one_div_le_one_div_of_le (show 0 < 2 * ch4LowerBoundS by positivity)
      (show 2 * ch4LowerBoundS ≤ 2 * S by linarith)
    linarith
  have hLlo : (35355339 / 100000000 : ℝ) < ch4UpperBoundL := by nlinarith
  have hLhi : ch4UpperBoundL < (35355340 / 100000000 : ℝ) := by nlinarith
  have hAhi : A < (110035742 / 100000000 : ℝ) := by
    have hb' : B < (164644661 / 100000000 : ℝ) := by dsimp [B]; linarith
    have hh := pow_lt_pow_left₀ hb' (show 0 ≤ B by linarith) (by decide : 2 ≠ 0)
    by_contra! hbad
    have hh' := pow_le_pow_left₀ (by norm_num : 0 ≤ (110035742 / 100000000 : ℝ)) hbad 2
    nlinarith only [hh, hAsq, hh']
  refine ⟨?_, hSbound, haBound, hk, ?_, by linarith⟩
  · rw [hφ]
    exact hmain
  · rw [hLow]
    dsimp [B]
    linarith

end F06FormalEconLab.Ch4
