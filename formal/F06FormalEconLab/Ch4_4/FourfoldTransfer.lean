import F06FormalEconLab.Ch4_4.Defs

namespace F06FormalEconLab.Ch4_4

/-- Ch. 4.4 Section 3.3: pulling back a full-domain convex competitor preserves convexity on `openQuadrant`. -/
theorem pullback_convexOn_openQuadrant
    {V : ℝ × ℝ → ℝ}
    (hVconv : ConvexOn ℝ reflectedSquare V)
    (ε : SignPair) :
    ConvexOn ℝ openQuadrant (pullback V ε) := by
  have hMaps : Set.MapsTo (signAction ε) openQuadrant reflectedSquare := by
    intro t ht
    rcases ht with ⟨⟨ht₁, ht₂⟩, ⟨ht₃, ht₄⟩⟩
    have bounds : ∀ r : ℝ, 0 < r → r < 1 →
        r ∈ Set.Ioo (-1 : ℝ) 1 ∧ -r ∈ Set.Ioo (-1 : ℝ) 1 := by
      intro r hpos hlt
      exact ⟨⟨lt_trans (by linarith only) hpos, hlt⟩,
        ⟨neg_lt_neg hlt, lt_trans (neg_lt_zero.mpr hpos) zero_lt_one⟩⟩
    obtain ⟨hFirst, hNegFirst⟩ := bounds _ ht₁ ht₂
    obtain ⟨hSecond, hNegSecond⟩ := bounds _ ht₃ ht₄
    cases ε
    · exact ⟨hFirst, hSecond⟩
    · exact ⟨hFirst, hNegSecond⟩
    · exact ⟨hNegFirst, hSecond⟩
    · exact ⟨hNegFirst, hNegSecond⟩
  refine ⟨(convex_Ioo 0 1).prod (convex_Ioo 0 1), ?_⟩
  intro x hx y hy a b ha hb hab
  have hAction : signAction ε (a • x + b • y) =
      a • signAction ε x + b • signAction ε y := by
    cases ε <;> apply Prod.ext <;>
      simp only [signAction, Prod.fst_add, Prod.snd_add,
        Prod.smul_fst, Prod.smul_snd, smul_eq_mul] <;> ring
  unfold pullback
  rw [hAction]
  exact hVconv.2 (x := signAction ε x) (y := signAction ε y) (hMaps hx) (hMaps hy) ha hb hab

/-- Ch. 4.4 Section 3.3: pulling back an obstacle-admissible competitor preserves obstacle admissibility on `openQuadrant`. -/
theorem pullback_aboveObstacle
    {V : ℝ × ℝ → ℝ} {A : ℝ}
    (hObstacle : ∀ x ∈ reflectedSquare, A * (|x.1| + |x.2|) ≤ V x)
    (ε : SignPair) :
    ∀ t ∈ openQuadrant, A * (t.1 + t.2) ≤ pullback V ε t := by
  intro t ht
  rcases ht with ⟨⟨ht₁, ht₂⟩, ⟨ht₃, ht₄⟩⟩
  have hMem : signAction ε t ∈ reflectedSquare := by
    have bounds : ∀ r : ℝ, 0 < r → r < 1 →
        r ∈ Set.Ioo (-1 : ℝ) 1 ∧ -r ∈ Set.Ioo (-1 : ℝ) 1 := by
      intro r hpos hlt
      exact ⟨⟨lt_trans (by linarith only) hpos, hlt⟩,
        ⟨neg_lt_neg hlt, lt_trans (neg_lt_zero.mpr hpos) zero_lt_one⟩⟩
    obtain ⟨hFirst, hNegFirst⟩ := bounds _ ht₁ ht₂
    obtain ⟨hSecond, hNegSecond⟩ := bounds _ ht₃ ht₄
    cases ε
    · exact ⟨hFirst, hSecond⟩
    · exact ⟨hFirst, hNegSecond⟩
    · exact ⟨hNegFirst, hSecond⟩
    · exact ⟨hNegFirst, hNegSecond⟩
  have h := hObstacle (signAction ε t) hMem
  cases ε <;> simpa only [pullback, signAction, Prod.fst, Prod.snd, abs_neg,
    abs_of_pos ht₁, abs_of_pos ht₃] using h

/-- Ch. 4.4 Section 3.3 & Milestone 2: fourfold minimizer transfer across arbitrary finite-energy convex competitors. -/
theorem reflectedMinimizer
    {U W : ℝ × ℝ → ℝ}
    (QuadrantFeasible FullDomainFeasible : (ℝ × ℝ → ℝ) → Prop)
    (QuadrantEnergy FullEnergy : (ℝ × ℝ → ℝ) → ℝ)
    (hQuadrantMin : ∀ f, QuadrantFeasible f → QuadrantEnergy U ≤ QuadrantEnergy f)
    (hReflectedFeasible : ∀ V, FullDomainFeasible V →
      ∀ ε : SignPair, QuadrantFeasible (pullback V ε))
    (hEnergyDecomp : ∀ V, FullDomainFeasible V →
      FullEnergy V =
        QuadrantEnergy (pullback V .pp) +
        QuadrantEnergy (pullback V .pm) +
        QuadrantEnergy (pullback V .mp) +
        QuadrantEnergy (pullback V .mm))
    (hWEnergy : FullEnergy W = 4 * QuadrantEnergy U) :
    ∀ V, FullDomainFeasible V → FullEnergy W ≤ FullEnergy V := by
  intro V hV
  rw [hWEnergy, hEnergyDecomp V hV]
  linarith only [hQuadrantMin _ (hReflectedFeasible V hV .pp),
    hQuadrantMin _ (hReflectedFeasible V hV .pm),
    hQuadrantMin _ (hReflectedFeasible V hV .mp),
    hQuadrantMin _ (hReflectedFeasible V hV .mm)]

end F06FormalEconLab.Ch4_4
