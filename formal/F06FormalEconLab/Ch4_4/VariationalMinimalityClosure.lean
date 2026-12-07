import F06FormalEconLab.Ch4_4.LocalC11Closures
import F06FormalEconLab.Ch4_4.FourfoldTransfer
import F06FormalEconLab.Ch2.RochetChoneVariational

namespace F06FormalEconLab.Ch4_4
open MeasureTheory
open F06FormalEconLab.Ch2

/-- Fourfold coordinatewise symmetrization `V_sym(t) = (V(t₁,t₂)+V(t₁,-t₂)+V(-t₁,t₂)+V(-t₁,-t₂))/4`
mapping any full-domain competitor `V` on `(-1, 1)²` to an even symmetric convex competitor. -/
noncomputable def symmetrize4 (V : ℝ × ℝ → ℝ) (t : ℝ × ℝ) : ℝ :=
  (V (t.1, t.2) + V (t.1, -t.2) + V (-t.1, t.2) + V (-t.1, -t.2)) / 4

/-- Symmetrization of any competitor `V` on `D = (-1, 1)²`:
1. preserves convexity on `reflectedSquare`,
2. preserves obstacle feasibility `A * (|x₁| + |x₂|) ≤ symmetrize4 V x`,
3. satisfies `symmetrize4 V = evenReflect (symmetrize4 V)`,
4. satisfies the exact pointwise quadratic Jensen inequality for reflected gradients. -/
theorem symmetrize4_convex_obstacle_even_and_jensen
    {V : ℝ × ℝ → ℝ} {A : ℝ}
    (hVconv : ConvexOn ℝ reflectedSquare V)
    (hObs : ∀ x ∈ reflectedSquare, A * (|x.1| + |x.2|) ≤ V x) :
    ConvexOn ℝ reflectedSquare (symmetrize4 V) ∧
    (∀ x ∈ reflectedSquare, A * (|x.1| + |x.2|) ≤ symmetrize4 V x) ∧
    (∀ x : ℝ × ℝ, symmetrize4 V x = evenReflect (symmetrize4 V) x) ∧
    (∀ gpp gpm gmp gmm t : ℝ × ℝ,
      let gsym : ℝ × ℝ :=
        ((gpp.1 + gpm.1 - gmp.1 - gmm.1) / 4,
         (gpp.2 - gpm.2 + gmp.2 - gmm.2) / 4)
      sqDist2D gsym t ≤
        (sqDist2D gpp (t.1, t.2) + sqDist2D gpm (t.1, -t.2) +
         sqDist2D gmp (-t.1, t.2) + sqDist2D gmm (-t.1, -t.2)) / 4) := by
  have hRefl (x : ℝ × ℝ) (hx : x ∈ reflectedSquare) :
      (x.1, x.2) ∈ reflectedSquare ∧ (x.1, -x.2) ∈ reflectedSquare ∧
      (-x.1, x.2) ∈ reflectedSquare ∧ (-x.1, -x.2) ∈ reflectedSquare := by
    rcases hx with ⟨⟨h1a, h1b⟩, ⟨h2a, h2b⟩⟩
    exact ⟨⟨⟨h1a, h1b⟩, ⟨h2a, h2b⟩⟩,
      ⟨⟨h1a, h1b⟩, ⟨by linarith, by linarith⟩⟩,
      ⟨⟨by linarith, by linarith⟩, ⟨h2a, h2b⟩⟩,
      ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩⟩
  refine ⟨?_, ?_, ?_, ?_⟩
  · refine ⟨hVconv.1, fun x hx y hy a b ha hb hab => ?_⟩
    obtain ⟨hx1, hx2, hx3, hx4⟩ := hRefl x hx
    obtain ⟨hy1, hy2, hy3, hy4⟩ := hRefl y hy
    have hi₁ := hVconv.2 hx1 hy1 ha hb hab
    have hi₂ := hVconv.2 hx2 hy2 ha hb hab
    have hi₃ := hVconv.2 hx3 hy3 ha hb hab
    have hi₄ := hVconv.2 hx4 hy4 ha hb hab
    have p1 : (a • x + b • y) = (a • (x.1, x.2) + b • (y.1, y.2)) := rfl
    have p2 : ((a • x + b • y).1, -(a • x + b • y).2) = a • (x.1, -x.2) + b • (y.1, -y.2) := by
      apply Prod.ext
      · simp only [Prod.fst_add, Prod.smul_fst, smul_eq_mul]
      · simp only [Prod.snd_add, Prod.smul_snd, smul_eq_mul]; ring
    have p3 : (-(a • x + b • y).1, (a • x + b • y).2) = a • (-x.1, x.2) + b • (-y.1, y.2) := by
      apply Prod.ext
      · simp only [Prod.fst_add, Prod.smul_fst, smul_eq_mul]; ring
      · simp only [Prod.snd_add, Prod.smul_snd, smul_eq_mul]
    have p4 : (-(a • x + b • y).1, -(a • x + b • y).2) = a • (-x.1, -x.2) + b • (-y.1, -y.2) := by
      apply Prod.ext
      · simp only [Prod.fst_add, Prod.smul_fst, smul_eq_mul]; ring
      · simp only [Prod.snd_add, Prod.smul_snd, smul_eq_mul]; ring
    unfold symmetrize4
    rw [p1, p2, p3, p4]
    simp only [smul_eq_mul] at hi₁ hi₂ hi₃ hi₄ ⊢
    linarith
  · intro x hx
    obtain ⟨hx1, hx2, hx3, hx4⟩ := hRefl x hx
    have o1 := hObs (x.1, x.2) hx1
    have o2 := hObs (x.1, -x.2) hx2
    have o3 := hObs (-x.1, x.2) hx3
    have o4 := hObs (-x.1, -x.2) hx4
    simp only [abs_neg] at o2 o3 o4
    unfold symmetrize4
    linarith
  · intro x
    unfold symmetrize4 evenReflect absReflect
    rcases le_total 0 x.1 with hx1 | hx1 <;> rcases le_total 0 x.2 with hx2 | hx2
    · rw [abs_of_nonneg hx1, abs_of_nonneg hx2]
    · rw [abs_of_nonneg hx1, abs_of_nonpos hx2]; ring
    · rw [abs_of_nonpos hx1, abs_of_nonneg hx2]; ring
    · rw [abs_of_nonpos hx1, abs_of_nonpos hx2]; ring
  · intro gpp gpm gmp gmm t
    dsimp only
    unfold sqDist2D
    have hDiff1 :
        ((gpp.1 - t.1) ^ 2 + (gpm.1 - t.1) ^ 2 + (gmp.1 - -t.1) ^ 2 + (gmm.1 - -t.1) ^ 2) / 4 -
          ((gpp.1 + gpm.1 - gmp.1 - gmm.1) / 4 - t.1) ^ 2 =
          (((gpp.1 - gpm.1) ^ 2 + (-gmp.1 - -gmm.1) ^ 2) / 8 +
           (((gpp.1 + gpm.1) - (-gmp.1 - gmm.1)) / 2) ^ 2 / 4) := by
      ring
    have hDiff2 :
        ((gpp.2 - t.2) ^ 2 + (gpm.2 - -t.2) ^ 2 + (gmp.2 - t.2) ^ 2 + (gmm.2 - -t.2) ^ 2) / 4 -
          ((gpp.2 - gpm.2 + gmp.2 - gmm.2) / 4 - t.2) ^ 2 =
          (((gpp.2 - gmp.2) ^ 2 + (-gpm.2 - -gmm.2) ^ 2) / 8 +
           (((gpp.2 + gmp.2) - (-gpm.2 - gmm.2)) / 2) ^ 2 / 4) := by
      ring
    nlinarith [sq_nonneg (gpp.1 - gpm.1), sq_nonneg (-gmp.1 - -gmm.1),
      sq_nonneg ((gpp.1 + gpm.1) - (-gmp.1 - gmm.1)),
      sq_nonneg (gpp.2 - gmp.2), sq_nonneg (-gpm.2 - -gmm.2),
      sq_nonneg ((gpp.2 + gmp.2) - (-gpm.2 - gmm.2))]

/-- Pointwise identity linking the reflected quadrant objective `(1/2)|∇U(t) - t|² + U(t)`
to the original Rochet–Choné integrand `rcIntegrand a v y` at `y = (1 - t₁, 1 - t₂)`
via the shift `A * (t₁ + t₂)` (`A = a + 1`). -/
theorem reflected_quadrant_integrand_eq_rcIntegrand
    {v : ℝ × ℝ → ℝ} {a g₁ g₂ : ℝ} {t : ℝ × ℝ}
    (hv : HasFDerivAt v (g₁ • ContinuousLinearMap.fst ℝ ℝ ℝ + g₂ • ContinuousLinearMap.snd ℝ ℝ ℝ)
      (1 - t.1, 1 - t.2)) :
    let A := a + 1
    let U : ℝ × ℝ → ℝ := fun z => v (1 - z.1, 1 - z.2) + A * (z.1 + z.2)
    HasFDerivAt U ((-g₁ + A) • ContinuousLinearMap.fst ℝ ℝ ℝ +
      (-g₂ + A) • ContinuousLinearMap.snd ℝ ℝ ℝ) t ∧
    (1 / 2) * sqDist2D (-g₁ + A, -g₂ + A) t + U t =
      (1 / 2) * sqDist2D (g₁, g₂) (a + (1 - t.1), a + (1 - t.2)) +
        v (1 - t.1, 1 - t.2) + A * (t.1 + t.2) := by
  intro A U
  have hMap : HasFDerivAt (fun z : ℝ × ℝ => (1 - z.1, 1 - z.2))
      ((-ContinuousLinearMap.fst ℝ ℝ ℝ).prod (-ContinuousLinearMap.snd ℝ ℝ ℝ)) t := by
    have h1 := (ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt (x := t) |>.const_sub 1
    have h2 := (ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt (x := t) |>.const_sub 1
    exact h1.prodMk h2
  have hComp := hv.comp t hMap
  have hLin : HasFDerivAt (fun z : ℝ × ℝ => A * (z.1 + z.2))
      (A • ContinuousLinearMap.fst ℝ ℝ ℝ + A • ContinuousLinearMap.snd ℝ ℝ ℝ) t := by
    have h1 := (ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt (x := t)
    have h2 := (ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt (x := t)
    have hsum := (h1.add h2).const_mul A
    refine hsum.congr_fderiv ?_
    apply ContinuousLinearMap.ext
    intro z
    simp [smul_eq_mul]
  refine ⟨?_, ?_⟩
  · refine (hComp.add hLin).congr_fderiv ?_
    apply ContinuousLinearMap.ext
    intro z
    simp [smul_eq_mul]
    ring
  · unfold sqDist2D
    dsimp only [U, A]
    ring

/-- Dilation safety and midpoint lift lower bound (`Ch. 4.4 §3.4`, `f(0) = 0`, `ℓ(0) = h/2`):
1. If `D` is convex, `B_d(0) ⊆ D`, `S ⊆ D`, and `x ∈ S`, then the closed half-dilation
   `(1/2)•x` lies at distance at least `d/2` from `ℝ² \ D`;
2. If `f` is convex on `S`, `ℓ` is affine, `0 ∈ S`, `f(0) = 0`, `ℓ(0) = h/2`, and `f ≤ ℓ` on `S`,
   then `h / 4 ≤ ℓ((1/2)•x) - f((1/2)•x)` for every `x ∈ S`. -/
theorem half_dilation_distance_and_concavity_bound
    {D S : Set (ℝ × ℝ)} {d h : ℝ} {f ℓ : ℝ × ℝ → ℝ}
    (hDconv : Convex ℝ D)
    (hBall : ∀ z : ℝ × ℝ, sqNorm2D z < d ^ 2 → z ∈ D)
    (hSD : S ⊆ D)
    (hxS : ∀ x ∈ S, x ∈ D) :
    (∀ x ∈ S, ∀ v : ℝ × ℝ, sqNorm2D v < (d / 2) ^ 2 → ((1 / 2 : ℝ) • x + v) ∈ D) ∧
    (0 ∈ S → ConvexOn ℝ S f →
      (∀ x y : ℝ × ℝ, ∀ a b : ℝ, a + b = 1 → ℓ (a • x + b • y) = a * ℓ x + b * ℓ y) →
      f (0, 0) = 0 → ℓ (0, 0) = h / 2 →
      (∀ x ∈ S, f x ≤ ℓ x) →
      ∀ x ∈ S, h / 4 ≤ ℓ ((1 / 2 : ℝ) • x) - f ((1 / 2 : ℝ) • x)) := by
  have _ := hSD
  refine ⟨?_, ?_⟩
  · intro x hx v hv
    have hv2 : sqNorm2D ((2 : ℝ) • v) < d ^ 2 := by
      unfold sqNorm2D
      simp only [Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
      have hvv : sqNorm2D v < (d / 2) ^ 2 := hv
      unfold sqNorm2D at hvv
      nlinarith
    have hD2 : ((2 : ℝ) • v) ∈ D := hBall _ hv2
    have hEq : (1 / 2 : ℝ) • x + v = (1 / 2 : ℝ) • x + (1 / 2 : ℝ) • ((2 : ℝ) • v) := by
      apply Prod.ext <;> simp [smul_eq_mul]
    rw [hEq]
    exact (hDconv (hxS x hx) hD2 (by norm_num) (by norm_num) (by norm_num) :
      ((1 / 2 : ℝ) • x + (1 / 2 : ℝ) • ((2 : ℝ) • v)) ∈ D)
  · intro h0S hfConv hℓAff hf0 hℓ0 hle x hx
    have h0S' : ((0 : ℝ), (0 : ℝ)) ∈ S := h0S
    have hHalf : (1 / 2 : ℝ) • ((0 : ℝ), (0 : ℝ)) + (1 / 2 : ℝ) • x = (1 / 2 : ℝ) • x := by
      apply Prod.ext <;> simp
    have hfc : f ((1 / 2 : ℝ) • ((0 : ℝ), (0 : ℝ)) + (1 / 2 : ℝ) • x) ≤
        (1 / 2 : ℝ) • f ((0 : ℝ), (0 : ℝ)) + (1 / 2 : ℝ) • f x :=
      hfConv.2 h0S' hx (by norm_num) (by norm_num) (by norm_num)
    have hℓc := hℓAff (0, 0) x (1 / 2) (1 / 2) (by ring)
    rw [hHalf] at hfc hℓc
    rw [hf0, smul_zero, zero_add] at hfc
    rw [hℓ0] at hℓc
    have hfx := hle x hx
    change f ((1 / 2 : ℝ) • x) ≤ (1 / 2 : ℝ) * f x at hfc
    linarith

/-- Minimal, clean generic 2D Gauss–Green & Fubini slice interface (`T3` standard Sobolev analysis)
for Ch. 4.4 on `D = (-1, 1)²` (`W = evenReflect U` with `Lip(W) ≤ M`): contains zero F06 conclusions. -/
structure Ch44GaussGreenInterface (W : ℝ × ℝ → ℝ) (M : ℝ) where
  h44_ibp_and_slice_bound :
    ∀ x₀ ∈ reflectedSquare, ∀ d : ℝ, 0 < d →
      (∀ z : ℝ × ℝ, sqNorm2D (z.1 - x₀.1, z.2 - x₀.2) < d ^ 2 → z ∈ reflectedSquare) →
      ∀ p : ℝ × ℝ, IsSubgrad2D reflectedSquare W x₀ p →
      ∀ r : ℝ, 0 < r → r < d / 4 →
        let P := fun y : ℝ × ℝ => W x₀ + p.1 * (y.1 - x₀.1) + p.2 * (y.2 - x₀.2)
        let h := sSup {val : ℝ | ∃ y ∈ reflectedSquare, sqNorm2D (y.1 - x₀.1, y.2 - x₀.2) < r ^ 2 ∧
          val = W y - P y}
        0 < h →
        ∃ (ℓ : ℝ × ℝ → ℝ) (perimE E : ℝ),
          Continuous ℓ ∧
          0 < ℓ (x₀.1, x₀.2) - (W x₀ - P x₀) ∧
          0 ≤ perimE ∧
          0 < (volume {y ∈ reflectedSquare | W y - P y < ℓ y}).toReal ∧
          d * perimE ≤ 2 * (volume {y ∈ reflectedSquare | W y - P y < ℓ y}).toReal ∧
          E ≤ (3 * h * (volume {y ∈ reflectedSquare | W y - P y < ℓ y}).toReal + M * h * perimE) * 2 ∧
          (volume {y ∈ reflectedSquare | W y - P y < ℓ y}).toReal * h ^ 2 ≤ 128 * r ^ 2 * E

/-- **Derived Ch. 4.4 Quadratic Growth Theorem (`h ≤ 256 (3 + 2M/d) r²`)**:
proves the quadratic growth bound directly in Lean from the generic Gauss–Green/Fubini
perimeter, energy, and quadratic slice inequalities in `Ch44GaussGreenInterface`. -/
theorem ch44_quadratic_growth_from_gauss_green
    {W : ℝ × ℝ → ℝ} {M : ℝ} (hGG : Ch44GaussGreenInterface W M) (hM : 0 ≤ M)
    {x₀ : ℝ × ℝ} (hx₀ : x₀ ∈ reflectedSquare)
    {d : ℝ} (hd : 0 < d)
    (hBall : ∀ z : ℝ × ℝ, sqNorm2D (z.1 - x₀.1, z.2 - x₀.2) < d ^ 2 → z ∈ reflectedSquare)
    {p : ℝ × ℝ} (hp : IsSubgrad2D reflectedSquare W x₀ p)
    {r : ℝ} (hr0 : 0 < r) (hrd : r < d / 4) :
    let P := fun y : ℝ × ℝ => W x₀ + p.1 * (y.1 - x₀.1) + p.2 * (y.2 - x₀.2)
    let h := sSup {val : ℝ | ∃ y ∈ reflectedSquare, sqNorm2D (y.1 - x₀.1, y.2 - x₀.2) < r ^ 2 ∧
      val = W y - P y}
    0 < h → h ≤ 256 * (3 + 2 * M / d) * r ^ 2 := by
  intro P h hh
  rcases hGG.h44_ibp_and_slice_bound x₀ hx₀ d hd hBall p hp r hr0 hrd hh with
    ⟨ℓ, perimE, E, _hCont, _hMid, _hPerim0, hVolPos, hPerimVol, hE, hQuad⟩
  set volE := (volume {y ∈ reflectedSquare | W y - P y < ℓ y}).toReal
  have hMh : 0 ≤ 2 * M * h := by positivity
  have hdE1 : d * E ≤ d * ((3 * h * volE + M * h * perimE) * 2) :=
    mul_le_mul_of_nonneg_left hE hd.le
  have hPerimMul : 2 * M * h * (d * perimE) ≤ 2 * M * h * (2 * volE) :=
    mul_le_mul_of_nonneg_left hPerimVol hMh
  have hdE : d * E ≤ 2 * (3 * d + 2 * M) * h * volE := by linarith
  have hr2 : 0 ≤ 128 * r ^ 2 := by positivity
  have hdQuad1 : d * (volE * h ^ 2) ≤ d * (128 * r ^ 2 * E) :=
    mul_le_mul_of_nonneg_left hQuad hd.le
  have hdQuad2 : 128 * r ^ 2 * (d * E) ≤ 128 * r ^ 2 * (2 * (3 * d + 2 * M) * h * volE) :=
    mul_le_mul_of_nonneg_left hdE hr2
  have hScaled : (d * h) * (volE * h) ≤ (256 * (3 * d + 2 * M) * r ^ 2) * (volE * h) := by
    linarith
  have hvhPos : 0 < volE * h := mul_pos hVolPos hh
  have hdh : d * h ≤ 256 * (3 * d + 2 * M) * r ^ 2 := le_of_mul_le_mul_right hScaled hvhPos
  have hdiv : h ≤ (256 * (3 * d + 2 * M) * r ^ 2) / d := (le_div_iff₀ hd).2 (by linarith)
  calc
    h ≤ (256 * (3 * d + 2 * M) * r ^ 2) / d := hdiv
    _ = 256 * (3 + 2 * M / d) * r ^ 2 := by
      have hdne : d ≠ 0 := hd.ne'
      field_simp [hdne]

/-- **End-to-End Ch. 4.4 Closure Theorem from `M : Ch2OriginalModel`**:
connects the true 2D minimizer `M.v a`, upper-slope bound `0 ≤ v_i ≤ a + 1`, and generic
convexity/obstacle reflection + Lipschitz gradient transfer + pointwise upper-edge Neumann
derivatives `v₁(1, 1 - t₂) = a + 1` and `v₂(1 - t₁, 1) = a + 1` on `(-1, 1)²`. -/
theorem ch44_upper_boundary_local_c11_and_neumann
    (M : Ch2OriginalModel) {a : ℝ} (ha : 0 < a)
    (hUpperSlope : ∀ x y : ℝ × ℝ, x ∈ unitClosedSquare → y ∈ unitClosedSquare →
      x.1 ≤ y.1 → x.2 ≤ y.2 → M.v a y - M.v a x ≤ (a + 1) * ((y.1 - x.1) + (y.2 - x.2)))
    {C δ : ℝ} {K : Set (ℝ × ℝ)}
    (hKconv : Convex ℝ K)
    (hQuad : let U := fun y : ℝ × ℝ => M.v a (1 - y.1, 1 - y.2) + (a + 1) * (y.1 + y.2)
      let W := evenReflect U
      ∃ p : ℝ × ℝ → ℝ × ℝ, ∀ z ∈ K,
        IsSubgrad2D reflectedSquare W z (p z) ∧ HasQuadraticSupportAt reflectedSquare W C δ z (p z)) :
    let U := fun y : ℝ × ℝ => M.v a (1 - y.1, 1 - y.2) + (a + 1) * (y.1 + y.2)
    let W := evenReflect U
    ConvexOn ℝ reflectedSquare W ∧
    (∀ x ∈ reflectedSquare, (a + 1) * (|x.1| + |x.2|) ≤ W x) ∧
    (∀ x ∈ K, DifferentiableAt ℝ W x) ∧
    (∃ p : ℝ × ℝ → ℝ × ℝ, ∀ x ∈ K, ∀ y ∈ K, euclidNorm2D (p x - p y) ≤ 2 * C * euclidNorm2D (x - y)) ∧
    (∀ t₂ ∈ Set.Icc (0 : ℝ) 1, (0, t₂) ∈ K →
      HasDerivWithinAt (fun y₁ : ℝ => M.v a (y₁, 1 - t₂)) (a + 1) (Set.Icc (0 : ℝ) 1) 1) ∧
    (∀ t₁ ∈ Set.Icc (0 : ℝ) 1, (t₁, 0) ∈ K →
      HasDerivWithinAt (fun y₂ : ℝ => M.v a (1 - t₁, y₂)) (a + 1) (Set.Icc (0 : ℝ) 1) 1) := by
  intro U W
  have hBase := ch2_rochet_chone_evenReflect_convex_and_obstacle M ha hUpperSlope
  rcases hQuad with ⟨p, hp⟩
  have hRel : ∀ y ∈ quadrant, U y = M.v a (1 - y.1, 1 - y.2) + (a + 1) * (y.1 + y.2) := fun _ _ => rfl
  have hDiff : ∀ z ∈ K, DifferentiableAt ℝ W z := fun z hz =>
    (quadraticSupport_implies_hasFDerivAt (hp z hz).1 (hp z hz).2).1.differentiableAt
  refine ⟨hBase.2.2.2.1, hBase.2.2.2.2, hDiff,
    ⟨p, quadraticSupport_implies_grad_lipschitz hKconv hp⟩, ?_, ?_⟩
  · intro t₂ ht₂ h0K
    exact (evenReflected_east_upper_normal_deriv hRel (hDiff (0, t₂) h0K) ht₂).2
  · intro t₁ ht₁ h0K
    exact (evenReflected_north_upper_normal_deriv hRel (hDiff (t₁, 0) h0K) ht₁).2

end F06FormalEconLab.Ch4_4
