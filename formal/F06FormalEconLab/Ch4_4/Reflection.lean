import F06FormalEconLab.Ch4_4.Defs

namespace F06FormalEconLab.Ch4_4

/-- Ch. 4.4 Main Milestone 1 theorem: convexity of coordinatewise even reflection on the open square. -/
theorem evenReflect_convex
    {U : ℝ × ℝ → ℝ}
    (hUconv : ConvexOn ℝ quadrant U)
    (hUmono :
      ∀ ⦃x y : ℝ × ℝ⦄,
        x ∈ quadrant →
        y ∈ quadrant →
        x.1 ≤ y.1 →
        x.2 ≤ y.2 →
        U x ≤ U y) :
    ConvexOn ℝ reflectedSquare (evenReflect U) := by
  have square_convex : Convex ℝ reflectedSquare :=
    (convex_Ioo (-1 : ℝ) 1).prod (convex_Ioo (-1 : ℝ) 1)
  refine ⟨square_convex, fun x hx y hy a b ha hb hab => ?_⟩
  have reflect_mem : ∀ z ∈ reflectedSquare, absReflect z ∈ quadrant :=
    fun z hz => ⟨⟨abs_nonneg _, (abs_lt.mpr hz.1).le⟩, ⟨abs_nonneg _, (abs_lt.mpr hz.2).le⟩⟩
  have abs_combo (r s : ℝ) : |a * r + b * s| ≤ a * |r| + b * |s| := by
    simpa only [abs_mul, abs_of_nonneg ha, abs_of_nonneg hb] using
      (abs_add_le (a * r) (b * s))
  calc
    evenReflect U (a • x + b • y) ≤ U (a • absReflect x + b • absReflect y) :=
      hUmono (reflect_mem _ (square_convex hx hy ha hb hab))
        (hUconv.1 (reflect_mem x hx) (reflect_mem y hy) ha hb hab)
        (abs_combo x.1 y.1) (abs_combo x.2 y.2)
    _ ≤ a • evenReflect U x + b • evenReflect U y :=
      hUconv.2 (reflect_mem x hx) (reflect_mem y hy) ha hb hab

/-- Ch. 4.4 Companion 1: reflected obstacle admissibility `A * (|x.1| + |x.2|) ≤ evenReflect U x`. -/
theorem evenReflect_aboveObstacle
    {U : ℝ × ℝ → ℝ} {A : ℝ}
    (hObstacle :
      ∀ x ∈ quadrant, A * (x.1 + x.2) ≤ U x) :
    ∀ x ∈ reflectedSquare,
      A * (|x.1| + |x.2|) ≤ evenReflect U x := by
  exact fun x hx =>
    hObstacle (absReflect x)
      ⟨⟨abs_nonneg _, (abs_lt.mpr hx.1).le⟩, ⟨abs_nonneg _, (abs_lt.mpr hx.2).le⟩⟩

/-- Ch. 4.4 Companion 2a: even symmetry in first coordinate. -/
theorem evenReflect_neg_fst
    (U : ℝ × ℝ → ℝ) (x : ℝ × ℝ) :
    evenReflect U (-x.1, x.2) = evenReflect U x := by
  simp only [evenReflect, absReflect, abs_neg]

/-- Ch. 4.4 Companion 2b: even symmetry in second coordinate. -/
theorem evenReflect_neg_snd
    (U : ℝ × ℝ → ℝ) (x : ℝ × ℝ) :
    evenReflect U (x.1, -x.2) = evenReflect U x := by
  simp only [evenReflect, absReflect, abs_neg]

/-- Ch. 4.4 Section 3.3: orthogonal reflection preserves squared gradient-target distance. -/
theorem reflection_grad_dist_sq
    (ε₁ ε₂ g₁ g₂ t₁ t₂ : ℝ)
    (h1 : ε₁ ^ 2 = 1) (h2 : ε₂ ^ 2 = 1) :
    (ε₁ * g₁ - t₁) ^ 2 + (ε₂ * g₂ - t₂) ^ 2 =
      (g₁ - ε₁ * t₁) ^ 2 + (g₂ - ε₂ * t₂) ^ 2 := by
  have reflect_sq (ε g t : ℝ) (h : ε ^ 2 = 1) :
      (ε * g - t) ^ 2 = (g - ε * t) ^ 2 := by
    calc
      (ε * g - t) ^ 2 = (ε * (g - ε * t)) ^ 2 := by
        rw [mul_sub, ← mul_assoc, ← pow_two, h, one_mul]
      _ = (g - ε * t) ^ 2 := by rw [mul_pow, h, one_mul]
  rw [reflect_sq ε₁ g₁ t₁ h1, reflect_sq ε₂ g₂ t₂ h2]

/-- Ch. 4.4 Section 3.3: fourfold energy comparison transfer (`E_W = 4 * E_U ≤ E_V`). -/
theorem fourfold_energy_transfer
    (E_U E_W E_V E_pp E_pm E_mp E_mm : ℝ)
    (hW : E_W = 4 * E_U)
    (hV : E_V = E_pp + E_pm + E_mp + E_mm)
    (h1 : E_U ≤ E_pp) (h2 : E_U ≤ E_pm)
    (h3 : E_U ≤ E_mp) (h4 : E_U ≤ E_mm) :
    E_W ≤ E_V := by
  linarith only [hW, hV, h1, h2, h3, h4]

end F06FormalEconLab.Ch4_4
