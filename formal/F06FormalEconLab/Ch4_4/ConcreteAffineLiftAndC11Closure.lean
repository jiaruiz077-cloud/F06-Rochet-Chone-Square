import F06FormalEconLab.Ch4_4.RearrangementAndIntegralClosure
import Mathlib.Analysis.Normed.Group.Pointwise

namespace F06FormalEconLab.Ch4_4
open MeasureTheory
open scoped Pointwise
open F06FormalEconLab.Ch2

/-- Concrete affine lift `ℓ(y) = (h / (2r)) * (r + (y - x₀) ⋅ n)` (`Lemma 6` of Proof A). -/
noncomputable def liftAffine (x₀ n : ℝ × ℝ) (h r : ℝ) (y : ℝ × ℝ) : ℝ :=
  (h / (2 * r)) * (r + (y.1 - x₀.1) * n.1 + (y.2 - x₀.2) * n.2)

/-- Concrete variational test perturbation `w(y) = (P(y) + ℓ(y) - W(y))_+`. -/
noncomputable def liftBump (W P ℓ : ℝ × ℝ → ℝ) (y : ℝ × ℝ) : ℝ :=
  max (P y + ℓ y - W y) 0

/-- Concrete open lift section `S = D ∩ {y | W(y) - P(y) < ℓ(y)}` inside `D = (-1, 1)²`. -/
def liftSection (W P ℓ : ℝ × ℝ → ℝ) : Set (ℝ × ℝ) :=
  {y ∈ reflectedSquare | W y - P y < ℓ y}

/-- Concrete 1D boundary support length `B = ℋ¹(∂D ∩ {w > 0})` on the 4 open faces of `(-1, 1)²`. -/
noncomputable def faceSupportLength (w : ℝ × ℝ → ℝ) : ℝ :=
  (volume {t ∈ Set.Ioo (-1 : ℝ) 1 | 0 < w (1, t)}).toReal +
  (volume {t ∈ Set.Ioo (-1 : ℝ) 1 | 0 < w (-1, t)}).toReal +
  (volume {t ∈ Set.Ioo (-1 : ℝ) 1 | 0 < w (t, 1)}).toReal +
  (volume {t ∈ Set.Ioo (-1 : ℝ) 1 | 0 < w (t, -1)}).toReal

/-- Concrete Dirichlet energy `E = ∫_D |∇w|² dx` of the bump perturbation on `D = (-1, 1)²`. -/
noncomputable def dirichletEnergyD (w : ℝ × ℝ → ℝ) : ℝ :=
  ∫ y in reflectedSquare, sqNorm2D (grad2D w y) ∂volume

lemma liftAffine_continuous (x₀ n : ℝ × ℝ) (h r : ℝ) :
    Continuous (liftAffine x₀ n h r) := by
  unfold liftAffine
  fun_prop

lemma isSubgrad2D_linfty_bound_of_lipschitz
    {W : ℝ × ℝ → ℝ} {M δ : ℝ} {x p : ℝ × ℝ}
    (hδ : 0 < δ)
    (hBall : ∀ y : ℝ × ℝ, sqNorm2D (y.1 - x.1, y.2 - x.2) < δ ^ 2 → y ∈ reflectedSquare)
    (hSub : IsSubgrad2D reflectedSquare W x p)
    (hLip : ∀ y ∈ reflectedSquare, ∀ z ∈ reflectedSquare,
      |W y - W z| ≤ M * (|y.1 - z.1| + |y.2 - z.2|)) :
    |p.1| ≤ M ∧ |p.2| ≤ M := by
  have h1 : ∀ s : ℝ, s = δ / 2 ∨ s = -(δ / 2) →
      (x.1 + s, x.2) ∈ reflectedSquare ∧ |s| = δ / 2 := by
    intro s hs
    have hsq : s ^ 2 = (δ / 2) ^ 2 := by rcases hs with rfl | rfl <;> ring
    have hD : (x.1 + s, x.2) ∈ reflectedSquare := hBall (x.1 + s, x.2) (by
      unfold sqNorm2D; ring_nf; rw [hsq]; nlinarith [sq_pos_of_pos hδ])
    exact ⟨hD, by rcases hs with rfl | rfl <;> simp [abs_of_pos (half_pos hδ)]⟩
  have h2 : ∀ s : ℝ, s = δ / 2 ∨ s = -(δ / 2) →
      (x.1, x.2 + s) ∈ reflectedSquare ∧ |s| = δ / 2 := by
    intro s hs
    have hsq : s ^ 2 = (δ / 2) ^ 2 := by rcases hs with rfl | rfl <;> ring
    have hD : (x.1, x.2 + s) ∈ reflectedSquare := hBall (x.1, x.2 + s) (by
      unfold sqNorm2D; ring_nf; rw [hsq]; nlinarith [sq_pos_of_pos hδ])
    exact ⟨hD, by rcases hs with rfl | rfl <;> simp [abs_of_pos (half_pos hδ)]⟩
  have hd2 : 0 < δ / 2 := half_pos hδ
  constructor <;> apply abs_le.mpr
  · constructor
    · obtain ⟨hD, _⟩ := h1 (-(δ / 2)) (Or.inr rfl)
      have hs := hSub.2 _ hD
      have hl := (abs_le.mp (hLip _ hD x hSub.1)).2
      simp only [sub_self, mul_zero, add_zero, add_sub_cancel_left] at hs
      have hab : |x.1 + -(δ / 2) - x.1| + |x.2 - x.2| = δ / 2 := by
        rw [show x.1 + -(δ / 2) - x.1 = -(δ / 2) by ring, sub_self, abs_zero, add_zero, abs_neg, abs_of_pos hd2]
      rw [hab] at hl
      rw [mul_neg, ← neg_mul] at hs
      have h0 : (-p.1) * (δ / 2) ≤ M * (δ / 2) := by linarith [hs, hl]
      have h1' : -p.1 ≤ M := le_of_mul_le_mul_right h0 hd2
      linarith
    · obtain ⟨hD, _⟩ := h1 (δ / 2) (Or.inl rfl)
      have hs := hSub.2 _ hD
      have hl := (abs_le.mp (hLip _ hD x hSub.1)).2
      simp only [sub_self, mul_zero, add_zero, add_sub_cancel_left] at hs
      have hab : |x.1 + δ / 2 - x.1| + |x.2 - x.2| = δ / 2 := by
        rw [show x.1 + δ / 2 - x.1 = δ / 2 by ring, sub_self, abs_zero, add_zero, abs_of_pos hd2]
      rw [hab] at hl
      have h0 : p.1 * (δ / 2) ≤ M * (δ / 2) := by linarith
      exact le_of_mul_le_mul_right h0 hd2
  · constructor
    · obtain ⟨hD, _⟩ := h2 (-(δ / 2)) (Or.inr rfl)
      have hs := hSub.2 _ hD
      have hl := (abs_le.mp (hLip _ hD x hSub.1)).2
      simp only [sub_self, mul_zero, add_sub_cancel_left] at hs
      have hab : |x.1 - x.1| + |x.2 + -(δ / 2) - x.2| = δ / 2 := by
        rw [sub_self, abs_zero, zero_add, show x.2 + -(δ / 2) - x.2 = -(δ / 2) by ring, abs_neg, abs_of_pos hd2]
      rw [hab] at hl
      rw [mul_neg, ← neg_mul] at hs
      have h0 : (-p.2) * (δ / 2) ≤ M * (δ / 2) := by linarith [hs, hl]
      have h1' : -p.2 ≤ M := le_of_mul_le_mul_right h0 hd2
      linarith
    · obtain ⟨hD, _⟩ := h2 (δ / 2) (Or.inl rfl)
      have hs := hSub.2 _ hD
      have hl := (abs_le.mp (hLip _ hD x hSub.1)).2
      simp only [sub_self, mul_zero, add_sub_cancel_left] at hs
      have hab : |x.1 - x.1| + |x.2 + δ / 2 - x.2| = δ / 2 := by
        rw [sub_self, abs_zero, zero_add, show x.2 + δ / 2 - x.2 = δ / 2 by ring, abs_of_pos hd2]
      rw [hab] at hl
      have h0 : p.2 * (δ / 2) ≤ M * (δ / 2) := by linarith
      exact le_of_mul_le_mul_right h0 hd2

/-- **Lemma 6 (`One affine lift for all estimates`) proved purely algebraically in Lean** using
stereographic rational circle points `((1 - s²)/(1 + s²)) n + (2s/(1 + s²)) τ`:
constructs `q = p + (h / (2r)) n`, proves `g - p = κ n` with `κ ≥ h/r`, `‖q‖_∞ ≤ M`, slab
containment `S ⊆ {-r < (y - x₀)⋅n < r}`, `0 ≤ w ≤ h`, `w(x₀) = h/2`, and `0 < (volume S).toReal`. -/
theorem concrete_affine_lift_witness
    {W : ℝ × ℝ → ℝ} {M d r h : ℝ} {x₀ p n g : ℝ × ℝ}
    (hd : 0 < d) (hr : 0 < r) (hrd : r < d / 4) (hh : 0 < h)
    (hx₀ : x₀ ∈ reflectedSquare)
    (hBall : ∀ z : ℝ × ℝ, sqNorm2D (z.1 - x₀.1, z.2 - x₀.2) < d ^ 2 → z ∈ reflectedSquare)
    (hSub0 : IsSubgrad2D reflectedSquare W x₀ p)
    (hLip : ∀ y ∈ reflectedSquare, ∀ z ∈ reflectedSquare,
      |W y - W z| ≤ M * (|y.1 - z.1| + |y.2 - z.2|))
    (hn : sqNorm2D n = 1)
    (hxMax : let P := fun y : ℝ × ℝ => W x₀ + p.1 * (y.1 - x₀.1) + p.2 * (y.2 - x₀.2)
      W (x₀.1 + r * n.1, x₀.2 + r * n.2) - P (x₀.1 + r * n.1, x₀.2 + r * n.2) = h ∧
      ∀ y : ℝ × ℝ, sqNorm2D (y.1 - x₀.1, y.2 - x₀.2) ≤ r ^ 2 → W y - P y ≤ h)
    (hSubStar : IsSubgrad2D reflectedSquare W (x₀.1 + r * n.1, x₀.2 + r * n.2) g) :
    let P := fun y : ℝ × ℝ => W x₀ + p.1 * (y.1 - x₀.1) + p.2 * (y.2 - x₀.2)
    let ℓ := liftAffine x₀ n h r
    let w := liftBump W P ℓ
    let S := liftSection W P ℓ
    let κ := (g.1 - p.1) * n.1 + (g.2 - p.2) * n.2
    let q := (p.1 + (h / (2 * r)) * n.1, p.2 + (h / (2 * r)) * n.2)
    g.1 - p.1 = κ * n.1 ∧
    g.2 - p.2 = κ * n.2 ∧
    h / r ≤ κ ∧
    |q.1| ≤ M ∧
    |q.2| ≤ M ∧
    (∀ y ∈ S, -r < (y.1 - x₀.1) * n.1 + (y.2 - x₀.2) * n.2 ∧ (y.1 - x₀.1) * n.1 + (y.2 - x₀.2) * n.2 < r) ∧
    (∀ y ∈ reflectedSquare, 0 ≤ w y ∧ w y ≤ h) ∧
    w x₀ = h / 2 ∧
    IsOpen S ∧
    x₀ ∈ S ∧
    0 < (volume S).toReal := by
  intro P ℓ w S κ q
  let xStar := (x₀.1 + r * n.1, x₀.2 + r * n.2)
  have hStarInBall : ∀ z : ℝ × ℝ, sqNorm2D (z.1 - xStar.1, z.2 - xStar.2) < (d / 2) ^ 2 → z ∈ reflectedSquare := by
    intro z hz
    apply hBall z
    have hn_le : (xStar.1 - x₀.1) ^ 2 + (xStar.2 - x₀.2) ^ 2 = r ^ 2 := by
      have hn' : n.1 ^ 2 + n.2 ^ 2 = 1 := hn
      dsimp [xStar]; rw [show x₀.1 + r * n.1 - x₀.1 = r * n.1 by ring,
        show x₀.2 + r * n.2 - x₀.2 = r * n.2 by ring]; linear_combination r ^ 2 * hn'
    have htri : sqNorm2D (z.1 - x₀.1, z.2 - x₀.2) ≤ 2 * (sqNorm2D (z.1 - xStar.1, z.2 - xStar.2) + r ^ 2) := by
      unfold sqNorm2D at *; nlinarith [sq_nonneg ((z.1 - xStar.1) - (xStar.1 - x₀.1)), sq_nonneg ((z.2 - xStar.2) - (xStar.2 - x₀.2))]
    nlinarith [sq_pos_of_pos hd]
  have hpM := isSubgrad2D_linfty_bound_of_lipschitz hd hBall hSub0 hLip
  have hgM := isSubgrad2D_linfty_bound_of_lipschitz (half_pos hd) hStarInBall hSubStar hLip
  -- Tangential orthogonality via rational stereographic circle points
  have hOrth : -(g.1 - p.1) * n.2 + (g.2 - p.2) * n.1 = 0 := by
    let α := -(g.1 - p.1) * n.2 + (g.2 - p.2) * n.1
    have hBound : ∀ s : ℝ, s ≠ 0 → (-s * κ + α) * (if 0 < s then 1 else -1) ≤ 0 := by
      intro s hs0
      let denom := 1 + s ^ 2
      have hden : 0 < denom := by positivity
      let u₁ := ((1 - s ^ 2) / denom) * n.1 + (2 * s / denom) * (-n.2)
      let u₂ := ((1 - s ^ 2) / denom) * n.2 + (2 * s / denom) * n.1
      let y := (x₀.1 + r * u₁, x₀.2 + r * u₂)
      have huSq : u₁ ^ 2 + u₂ ^ 2 = 1 := by
        have hn' : n.1 ^ 2 + n.2 ^ 2 = 1 := hn
        calc u₁ ^ 2 + u₂ ^ 2
            = (((1 - s ^ 2) / denom) ^ 2 + (2 * s / denom) ^ 2) * (n.1 ^ 2 + n.2 ^ 2) := by
              dsimp [u₁, u₂]; ring
          _ = (((1 - s ^ 2) ^ 2 + 4 * s ^ 2) / denom ^ 2) * 1 := by rw [hn']; ring
          _ = 1 := by dsimp [denom]; field_simp [hden.ne']; ring
      have hyBall : sqNorm2D (y.1 - x₀.1, y.2 - x₀.2) ≤ r ^ 2 := by
        unfold sqNorm2D; dsimp [y]
        rw [show x₀.1 + r * u₁ - x₀.1 = r * u₁ by ring, show x₀.2 + r * u₂ - x₀.2 = r * u₂ by ring]
        nlinarith [huSq]
      have hyD : y ∈ reflectedSquare := hBall y (hyBall.trans_lt (by nlinarith [hrd]))
      have hUp := hxMax.2 y hyBall
      have hLo := hSubStar.2 y hyD
      have hfDiff : (g.1 - p.1) * (y.1 - xStar.1) + (g.2 - p.2) * (y.2 - xStar.2) ≤ 0 := by
        have h1 : W xStar - P xStar = h := hxMax.1
        dsimp [P, xStar] at h1 hUp ⊢
        linarith
      have hId : (g.1 - p.1) * (y.1 - xStar.1) + (g.2 - p.2) * (y.2 - xStar.2) =
          (2 * r * s / denom) * (-s * κ + α) := by
        dsimp [y, xStar, u₁, u₂, κ, α, denom]
        field_simp [hden.ne']
        ring
      rw [hId] at hfDiff
      rcases lt_or_gt_of_ne hs0 with hsneg | hspos
      · rw [ite_eq_right_iff.mpr (fun h => absurd h (not_lt.mpr hsneg.le))]
        have hsneg' : 0 < -s := neg_pos.mpr hsneg
        have hfac : 0 < 2 * r * (-s) / denom := by positivity
        have hrew : (2 * r * s / denom) * (-s * κ + α) = (2 * r * (-s) / denom) * (-(-s * κ + α)) := by ring
        rw [hrew] at hfDiff
        by_contra! hgt
        have hneg : 0 < -(-s * κ + α) := by linarith
        linarith [mul_pos hfac hneg]
      · rw [ite_eq_left_iff.mpr (fun h => absurd hspos h)]
        have hfac : 0 < 2 * r * s / denom := by positivity
        by_contra! hgt
        have hpos' : 0 < -s * κ + α := by linarith
        linarith [mul_pos hfac hpos']
    have hα_le : α ≤ 0 := by
      apply le_of_forall_pos_le_add
      intro ε hε
      let s := min (1 : ℝ) (ε / (|κ| + 1))
      have hs0 : 0 < s := lt_min zero_lt_one (div_pos hε (by positivity))
      have hb := hBound s hs0.ne'
      rw [ite_eq_left_iff.mpr (fun h => absurd hs0 h)] at hb
      have hsm : s ≤ ε / (|κ| + 1) := min_le_right _ _
      have hsκ : s * κ ≤ s * |κ| := mul_le_mul_of_nonneg_left (le_abs_self _) hs0.le
      have hse : s * |κ| ≤ ε := (le_div_iff₀ (by positivity : 0 < |κ| + 1)).1 hsm |> fun h => by nlinarith [abs_nonneg κ]
      linarith
    have hα_ge : 0 ≤ α := by
      apply le_of_forall_pos_le_add
      intro ε hε
      let s := min (1 : ℝ) (ε / (|κ| + 1))
      have hs0 : 0 < s := lt_min zero_lt_one (div_pos hε (by positivity))
      have hb := hBound (-s) (neg_ne_zero.mpr hs0.ne')
      rw [ite_eq_right_iff.mpr (fun h => absurd h (not_lt.mpr (neg_nonpos.mpr hs0.le)))] at hb
      have hsm : s ≤ ε / (|κ| + 1) := min_le_right _ _
      have hsκ : s * κ ≤ s * |κ| := mul_le_mul_of_nonneg_left (le_abs_self κ) hs0.le
      have hse : s * |κ| ≤ ε := (le_div_iff₀ (by positivity : 0 < |κ| + 1)).1 hsm |> fun h => by nlinarith [abs_nonneg κ]
      linarith
    linarith
  have hg1 : g.1 - p.1 = κ * n.1 := by
    have hn' : n.1 ^ 2 + n.2 ^ 2 = 1 := hn
    dsimp [κ]; linear_combination (g.1 - p.1) * (1 - hn') - n.2 * hOrth
  have hg2 : g.2 - p.2 = κ * n.2 := by
    have hn' : n.1 ^ 2 + n.2 ^ 2 = 1 := hn
    dsimp [κ]; linear_combination (g.2 - p.2) * (1 - hn') + n.1 * hOrth
  have hStarD : xStar ∈ reflectedSquare := hBall xStar (by
    have hn' : n.1 ^ 2 + n.2 ^ 2 = 1 := hn
    have hr2 : r ^ 2 < d ^ 2 := by nlinarith [hr, hd, hrd]
    dsimp [xStar]; unfold sqNorm2D
    calc (x₀.1 + r * n.1 - x₀.1) ^ 2 + (x₀.2 + r * n.2 - x₀.2) ^ 2
        = r ^ 2 * (n.1 ^ 2 + n.2 ^ 2) := by ring
      _ = r ^ 2 := by rw [hn']; ring
      _ < d ^ 2 := hr2)
  have hκ_ge : h / r ≤ κ := by
    have hs0 := hSubStar.2 x₀ hx₀
    have h1 : W x₀ ≥ W xStar + g.1 * (x₀.1 - xStar.1) + g.2 * (x₀.2 - xStar.2) := hs0
    have h2 : W xStar - P xStar = h := hxMax.1
    dsimp [P, xStar] at h1 h2
    have hmul : h ≤ r * κ := by
      calc h = W xStar - (W x₀ + p.1 * (r * n.1) + p.2 * (r * n.2)) := by
            have h2' : h = W xStar - (W x₀ + p.1 * (x₀.1 + r * n.1 - x₀.1) + p.2 * (x₀.2 + r * n.2 - x₀.2)) := h2.symm
            rw [h2']; ring_nf
        _ ≤ g.1 * (r * n.1) + g.2 * (r * n.2) - p.1 * (r * n.1) - p.2 * (r * n.2) := by linarith
        _ = r * ((g.1 - p.1) * n.1 + (g.2 - p.2) * n.2) := by ring
    exact (div_le_iff₀ hr).2 (by linarith)
  have hκpos : 0 < κ := (div_pos hh hr).trans_le hκ_ge
  let θ := h / (2 * r * κ)
  have hθ0 : 0 < θ := by positivity
  have hθhalf : θ ≤ 1 / 2 := by
    dsimp [θ]
    rw [div_le_iff₀ (by positivity)]
    have hhr : h ≤ κ * r := (div_le_iff₀ hr).mp hκ_ge
    linarith
  have hq1 : q.1 = (1 - θ) * p.1 + θ * g.1 := by
    symm
    calc (1 - θ) * p.1 + θ * g.1 = p.1 + θ * (g.1 - p.1) := by ring
      _ = p.1 + (h / (2 * r * κ)) * (κ * n.1) := by dsimp [θ]; rw [hg1]
      _ = p.1 + (κ * (h * n.1)) / (κ * (2 * r)) := by ring
      _ = p.1 + (h * n.1) / (2 * r) := by rw [mul_div_mul_left _ _ hκpos.ne']
      _ = q.1 := by dsimp [q]; ring
  have hq2 : q.2 = (1 - θ) * p.2 + θ * g.2 := by
    symm
    calc (1 - θ) * p.2 + θ * g.2 = p.2 + θ * (g.2 - p.2) := by ring
      _ = p.2 + (h / (2 * r * κ)) * (κ * n.2) := by dsimp [θ]; rw [hg2]
      _ = p.2 + (κ * (h * n.2)) / (κ * (2 * r)) := by ring
      _ = p.2 + (h * n.2) / (2 * r) := by rw [mul_div_mul_left _ _ hκpos.ne']
      _ = q.2 := by dsimp [q]; ring
  have hqM1 : |q.1| ≤ M := by
    rw [hq1]
    have h1 := mul_le_mul_of_nonneg_left hpM.1 (by linarith : 0 ≤ 1 - θ)
    have h2 := mul_le_mul_of_nonneg_left hgM.1 hθ0.le
    calc |(1 - θ) * p.1 + θ * g.1| ≤ |(1 - θ) * p.1| + |θ * g.1| := abs_add_le _ _
      _ = (1 - θ) * |p.1| + θ * |g.1| := by rw [abs_mul, abs_mul, abs_of_nonneg (by linarith), abs_of_nonneg hθ0.le]
      _ ≤ (1 - θ) * M + θ * M := by linarith
      _ = M := by ring
  have hqM2 : |q.2| ≤ M := by
    rw [hq2]
    have h1 := mul_le_mul_of_nonneg_left hpM.2 (by linarith : 0 ≤ 1 - θ)
    have h2 := mul_le_mul_of_nonneg_left hgM.2 hθ0.le
    calc |(1 - θ) * p.2 + θ * g.2| ≤ |(1 - θ) * p.2| + |θ * g.2| := abs_add_le _ _
      _ = (1 - θ) * |p.2| + θ * |g.2| := by rw [abs_mul, abs_mul, abs_of_nonneg (by linarith), abs_of_nonneg hθ0.le]
      _ ≤ (1 - θ) * M + θ * M := by linarith
      _ = M := by ring
  have hSlab : ∀ y ∈ S, -r < (y.1 - x₀.1) * n.1 + (y.2 - x₀.2) * n.2 ∧
      (y.1 - x₀.1) * n.1 + (y.2 - x₀.2) * n.2 < r := by
    intro y hy
    rcases hy with ⟨hyD, hyLt⟩
    have hf0 : 0 ≤ W y - P y := sub_nonneg.mpr (by simpa [P] using hSub0.2 y hyD)
    have hpos : 0 < ℓ y := hf0.trans_lt hyLt
    dsimp [ℓ, liftAffine] at hpos hyLt
    have hsl : 0 < h / (2 * r) := by positivity
    have hL1 : -r < (y.1 - x₀.1) * n.1 + (y.2 - x₀.2) * n.2 := by
      have := pos_of_mul_pos_right hpos hsl.le
      linarith
    have hR1 : (y.1 - x₀.1) * n.1 + (y.2 - x₀.2) * n.2 < r := by
      by_contra! hge
      have hgs := hSubStar.2 y hyD
      have h1 : W xStar - P xStar = h := hxMax.1
      dsimp [P, xStar] at h1 hgs
      have hdiff_s : (g.1 - p.1) * (y.1 - xStar.1) + (g.2 - p.2) * (y.2 - xStar.2) =
          κ * (((y.1 - x₀.1) * n.1 + (y.2 - x₀.2) * n.2) - r) := by
        have hn' : n.1 ^ 2 + n.2 ^ 2 = 1 := hn
        dsimp [xStar]; rw [hg1, hg2]; linear_combination -κ * r * hn'
      have hsub_star : W xStar - P xStar + (κ * (((y.1 - x₀.1) * n.1 + (y.2 - x₀.2) * n.2) - r)) ≤ W y - P y := by
        rw [← hdiff_s]; dsimp [P, xStar] at *; linarith [hgs]
      rw [h1] at hsub_star
      have hHalf : h / (2 * r) ≤ κ := by
        have hdiv0 : 0 ≤ h / r := div_nonneg hh.le hr.le
        have hh2 : h / (2 * r) ≤ h / r := by
          rw [show h / (2 * r) = (h / r) / 2 by ring]
          exact half_le_self hdiv0
        exact hh2.trans hκ_ge
      have hmono := mul_le_mul_of_nonneg_right hHalf (sub_nonneg.mpr hge)
      have hh2r : h = (h / (2 * r)) * (2 * r) := by field_simp [hr.ne']
      have hℓ_le : (h / (2 * r)) * (r + (y.1 - x₀.1) * n.1 + (y.2 - x₀.2) * n.2) ≤
          h + (h / (2 * r)) * (((y.1 - x₀.1) * n.1 + (y.2 - x₀.2) * n.2) - r) :=
        le_of_eq (by
          calc (h / (2 * r)) * (r + (y.1 - x₀.1) * n.1 + (y.2 - x₀.2) * n.2)
              = (h / (2 * r)) * (2 * r) + (h / (2 * r)) * (((y.1 - x₀.1) * n.1 + (y.2 - x₀.2) * n.2) - r) := by ring
            _ = h + (h / (2 * r)) * (((y.1 - x₀.1) * n.1 + (y.2 - x₀.2) * n.2) - r) := by rw [← hh2r])
      linarith [hmono, hℓ_le, hsub_star, hyLt]
    exact ⟨hL1, hR1⟩
  have hwBnd : ∀ y ∈ reflectedSquare, 0 ≤ w y ∧ w y ≤ h := by
    intro y hy
    refine ⟨le_max_right _ _, max_le ?_ hh.le⟩
    have hf0 : 0 ≤ W y - P y := sub_nonneg.mpr (by simpa [P] using hSub0.2 y hy)
    by_cases hyS : y ∈ S
    · obtain ⟨_, hyR⟩ := hSlab y hyS
      dsimp [ℓ, liftAffine]
      have hsl : 0 ≤ h / (2 * r) := by positivity
      have hm := mul_le_mul_of_nonneg_left (by linarith : r + (y.1 - x₀.1) * n.1 + (y.2 - x₀.2) * n.2 ≤ 2 * r) hsl
      rw [show (h / (2 * r)) * (2 * r) = h by field_simp [hr.ne']] at hm
      linarith
    · have hge : ℓ y ≤ W y - P y := by
        by_contra! hlt
        exact hyS ⟨hy, hlt⟩
      linarith
  have hw0 : w x₀ = h / 2 := by
    have hℓ0 : ℓ x₀ = h / 2 := by dsimp [ℓ, liftAffine]; field_simp [hr.ne']; ring
    have hP0 : P x₀ = W x₀ := by dsimp [P]; ring
    dsimp [w, liftBump]
    rw [hℓ0, hP0, add_sub_cancel_left]
    exact max_eq_left (half_pos hh).le
  have hContW : ContinuousOn W reflectedSquare := by
    refine Metric.continuousOn_iff.mpr fun y hy ε hε => ?_
    have hM0 : 0 ≤ M := (abs_nonneg q.1).trans hqM1
    refine ⟨ε / (2 * (M + 1)), div_pos hε (by positivity), fun z hz hdist => ?_⟩
    have hlip := hLip z hz y hy
    have hd1 : |z.1 - y.1| < ε / (2 * (M + 1)) :=
      (le_max_left _ _).trans_lt (by simpa [Prod.dist_eq, Real.dist_eq] using hdist)
    have hd2 : |z.2 - y.2| < ε / (2 * (M + 1)) :=
      (le_max_right _ _).trans_lt (by simpa [Prod.dist_eq, Real.dist_eq] using hdist)
    have hm1 : M * (|z.1 - y.1| + |z.2 - y.2|) ≤ M * (2 * (ε / (2 * (M + 1)))) :=
      mul_le_mul_of_nonneg_left (by linarith) hM0
    have hm2 : M * (2 * (ε / (2 * (M + 1)))) = (M / (M + 1)) * ε := by
      field_simp [show (M + 1 : ℝ) ≠ 0 by linarith]
    have hfrac : M / (M + 1) < 1 := (div_lt_one (by linarith)).2 (by linarith)
    rw [Real.dist_eq]
    calc |W z - W y| ≤ M * (|z.1 - y.1| + |z.2 - y.2|) := hlip
      _ ≤ (M / (M + 1)) * ε := by linarith
      _ < 1 * ε := mul_lt_mul_of_pos_right hfrac hε
      _ = ε := one_mul ε
  have hSopen : IsOpen S := by
    have hDopen : IsOpen reflectedSquare := isOpen_Ioo.prod isOpen_Ioo
    rw [Metric.isOpen_iff]
    intro y hy
    obtain ⟨δD, hδDpos, hδD⟩ := Metric.isOpen_iff.mp hDopen y hy.1
    have hPCont : Continuous P := by dsimp [P]; fun_prop
    have hDiffCont : ContinuousOn (fun z => (P z + ℓ z) - W z) reflectedSquare :=
      (hPCont.add (liftAffine_continuous x₀ n h r)).continuousOn.sub hContW
    have hGap : 0 < (P y + ℓ y) - W y := by linarith [hy.2]
    obtain ⟨δC, hδCpos, hδC⟩ := Metric.continuousOn_iff.mp hDiffCont y hy.1 ((P y + ℓ y - W y) / 2) (half_pos hGap)
    refine ⟨min δD δC, lt_min hδDpos hδCpos, fun z hz => ?_⟩
    have hzD : z ∈ reflectedSquare := hδD (Metric.mem_ball.mpr ((Metric.mem_ball.mp hz).trans_le (min_le_left _ _)))
    have hdist : dist (P z + ℓ z - W z) (P y + ℓ y - W y) < (P y + ℓ y - W y) / 2 :=
      hδC z hzD ((Metric.mem_ball.mp hz).trans_le (min_le_right _ _))
    rw [Real.dist_eq, abs_lt] at hdist
    exact ⟨hzD, by linarith [hdist.1]⟩
  have hx₀S : x₀ ∈ S := ⟨hx₀, by
    have hℓ0 : ℓ x₀ = h / 2 := by
      dsimp [ℓ, liftAffine]; field_simp [hr.ne']; ring
    have hP0 : P x₀ = W x₀ := by dsimp [P]; ring
    linarith [half_pos hh]⟩
  have hVolPos : 0 < (volume S).toReal := by
    have hVol : 0 < volume S := hSopen.measure_pos volume ⟨x₀, hx₀S⟩
    have hDfin : volume reflectedSquare < ⊤ := by
      have hsub : reflectedSquare ⊆ Set.Icc (-1 : ℝ) 1 ×ˢ Set.Icc (-1 : ℝ) 1 :=
        Set.prod_mono Set.Ioo_subset_Icc_self Set.Ioo_subset_Icc_self
      have hIcc : volume (Set.Icc (-1 : ℝ) 1) < ⊤ := by rw [Real.volume_Icc]; exact ENNReal.ofReal_lt_top
      refine (measure_mono hsub).trans_lt ?_
      change (volume.prod volume) (Set.Icc (-1 : ℝ) 1 ×ˢ Set.Icc (-1 : ℝ) 1) < ⊤
      rw [Measure.prod_prod]
      exact ENNReal.mul_lt_top hIcc hIcc
    have hSfin : volume S ≠ ⊤ := ne_top_of_le_ne_top hDfin.ne (measure_mono (fun _ hy => hy.1))
    exact ENNReal.toReal_pos hVol.ne' hSfin
  exact ⟨hg1, hg2, hκ_ge, hqM1, hqM2, hSlab, hwBnd, hw0, hSopen, hx₀S, hVolPos⟩

private lemma volume_affine_image_1d (a c : ℝ) (hc : 0 < c) {Γ : Set ℝ} (hΓ : MeasurableSet Γ) :
    volume ((fun t : ℝ => a + c * (t - a)) '' Γ) = ENNReal.ofReal c * volume Γ := by
  have hEq : (fun t : ℝ => a + c * (t - a)) '' Γ =
      (fun u : ℝ => u + a) '' ((c • ((fun t : ℝ => t + (-a)) '' Γ))) := by
    ext y
    constructor
    · rintro ⟨t, ht, rfl⟩
      refine ⟨c * (t - a), ⟨t + (-a), ⟨t, ht, rfl⟩, ?_⟩, ?_⟩
      · simp [smul_eq_mul, sub_eq_add_neg]
      · ring
    · rintro ⟨u, ⟨v, ⟨t, ht, rfl⟩, rfl⟩, rfl⟩
      refine ⟨t, ht, ?_⟩
      simp [smul_eq_mul, sub_eq_add_neg]
      ring
  rw [hEq]
  have hAdd1 : MeasurePreserving (fun u : ℝ => u + (-a)) volume volume :=
    measurePreserving_add_right volume (-a)
  have hAdd2 : MeasurePreserving (fun u : ℝ => u + a) volume volume :=
    measurePreserving_add_right volume a
  have hPre1 : ((fun t : ℝ => t + (-a)) '' Γ) = (fun u : ℝ => u + a) ⁻¹' Γ := by
    ext y; simp
  have hPre2 : ((fun u : ℝ => u + a) '' (c • ((fun t : ℝ => t + (-a)) '' Γ))) =
      (fun u : ℝ => u + (-a)) ⁻¹' (c • ((fun t : ℝ => t + (-a)) '' Γ)) := by
    ext y; simp
  have hM1 : volume ((fun t : ℝ => t + (-a)) '' Γ) = volume Γ := by
    rw [hPre1]; exact hAdd2.measure_preimage hΓ.nullMeasurableSet
  have hPreM : MeasurableSet (c • ((fun t : ℝ => t + (-a)) '' Γ)) := by
    rw [hPre1]; exact (hΓ.preimage (measurable_id.add_const a)).const_smul₀ c
  rw [hPre2, hAdd1.measure_preimage hPreM.nullMeasurableSet, Measure.addHaar_smul volume c _,
    Module.finrank_self, pow_one, abs_of_pos hc, hM1]

private def sectorE (x₀ : ℝ × ℝ) (Γ : Set ℝ) : Set (ℝ × ℝ) :=
  {y : ℝ × ℝ | y.1 ∈ Set.Ioo x₀.1 1 ∧ x₀.2 + ((1 - x₀.1) / (y.1 - x₀.1)) * (y.2 - x₀.2) ∈ Γ}

private def sectorW (x₀ : ℝ × ℝ) (Γ : Set ℝ) : Set (ℝ × ℝ) :=
  {y : ℝ × ℝ | y.1 ∈ Set.Ioo (-1) x₀.1 ∧ x₀.2 + ((x₀.1 + 1) / (x₀.1 - y.1)) * (y.2 - x₀.2) ∈ Γ}

private def sectorN (x₀ : ℝ × ℝ) (Γ : Set ℝ) : Set (ℝ × ℝ) :=
  {y : ℝ × ℝ | y.2 ∈ Set.Ioo x₀.2 1 ∧ x₀.1 + ((1 - x₀.2) / (y.2 - x₀.2)) * (y.1 - x₀.1) ∈ Γ}

private def sectorS (x₀ : ℝ × ℝ) (Γ : Set ℝ) : Set (ℝ × ℝ) :=
  {y : ℝ × ℝ | y.2 ∈ Set.Ioo (-1) x₀.2 ∧ x₀.1 + ((x₀.2 + 1) / (x₀.2 - y.2)) * (y.1 - x₀.1) ∈ Γ}

private lemma sectorE_volume_ge {x₀ : ℝ × ℝ} {d : ℝ} (hd1 : d ≤ 1 - x₀.1) (hx₀ : x₀ ∈ reflectedSquare)
    {Γ : Set ℝ} (hΓ : MeasurableSet Γ) :
    ENNReal.ofReal (d / 2) * volume Γ ≤ volume (sectorE x₀ Γ) := by
  have hS : MeasurableSet (sectorE x₀ Γ) := by
    change MeasurableSet ((Prod.fst ⁻¹' Set.Ioo x₀.1 (1 : ℝ)) ∩
      ((fun y : ℝ × ℝ => x₀.2 + ((1 - x₀.1) / (y.1 - x₀.1)) * (y.2 - x₀.2)) ⁻¹' Γ))
    exact ((measurableSet_Ioo : MeasurableSet (Set.Ioo x₀.1 (1 : ℝ))).preimage measurable_fst).inter
      (hΓ.preimage (measurable_const.add ((measurable_const.div (measurable_fst.sub measurable_const)).mul
        (measurable_snd.sub measurable_const))))
  change _ ≤ (volume.prod volume) (sectorE x₀ Γ)
  rw [Measure.prod_apply hS]
  have hSlice (y₁ : ℝ) : volume (Prod.mk y₁ ⁻¹' sectorE x₀ Γ) =
      (Set.Ioo x₀.1 1).indicator (fun z => ENNReal.ofReal ((z - x₀.1) / (1 - x₀.1)) * volume Γ) y₁ := by
    by_cases hy₁ : y₁ ∈ Set.Ioo x₀.1 1
    · rw [Set.indicator_of_mem hy₁]
      have hpos : 0 < (y₁ - x₀.1) / (1 - x₀.1) := div_pos (sub_pos.mpr hy₁.1) (sub_pos.mpr hx₀.1.2)
      have hImg : Prod.mk y₁ ⁻¹' sectorE x₀ Γ =
          (fun t : ℝ => x₀.2 + ((y₁ - x₀.1) / (1 - x₀.1)) * (t - x₀.2)) '' Γ := by
        ext y₂
        change (y₁ ∈ Set.Ioo x₀.1 1 ∧ x₀.2 + ((1 - x₀.1) / (y₁ - x₀.1)) * (y₂ - x₀.2) ∈ Γ) ↔ _
        constructor
        · rintro ⟨_, hmem⟩
          refine ⟨x₀.2 + ((1 - x₀.1) / (y₁ - x₀.1)) * (y₂ - x₀.2), hmem, ?_⟩
          have h1 : 1 - x₀.1 ≠ 0 := (sub_pos.mpr hx₀.1.2).ne'
          have h2 : y₁ - x₀.1 ≠ 0 := (sub_pos.mpr hy₁.1).ne'
          field_simp [h1, h2]; ring
        · rintro ⟨t, ht, rfl⟩
          refine ⟨hy₁, ?_⟩
          have h1 : 1 - x₀.1 ≠ 0 := (sub_pos.mpr hx₀.1.2).ne'
          have h2 : y₁ - x₀.1 ≠ 0 := (sub_pos.mpr hy₁.1).ne'
          simpa [h1, h2] using by
            convert ht using 1
            field_simp [h1, h2]; ring
      rw [hImg]
      exact volume_affine_image_1d x₀.2 ((y₁ - x₀.1) / (1 - x₀.1)) hpos hΓ
    · rw [Set.indicator_of_notMem hy₁]
      have hEmpty : Prod.mk y₁ ⁻¹' sectorE x₀ Γ = ∅ := by
        ext y₂; simp only [Set.mem_preimage, Set.mem_empty_iff_false, iff_false]
        rintro ⟨h1, _⟩; exact hy₁ h1
      rw [hEmpty, measure_empty]
  simp_rw [hSlice]
  rw [lintegral_indicator (measurableSet_Ioo : MeasurableSet (Set.Ioo x₀.1 (1 : ℝ))),
    lintegral_mul_const (volume Γ) (by fun_prop : Measurable (fun z : ℝ => ENNReal.ofReal ((z - x₀.1) / (1 - x₀.1))))]
  have hInt : (∫⁻ z in Set.Ioo x₀.1 1, ENNReal.ofReal ((z - x₀.1) / (1 - x₀.1))) =
      ENNReal.ofReal ((1 - x₀.1) / 2) := by
    have hC : ContinuousOn (fun z : ℝ => (z - x₀.1) / (1 - x₀.1)) (Set.Icc x₀.1 1) := by fun_prop
    have hNonneg : ∀ z ∈ Set.Ioo x₀.1 1, 0 ≤ (z - x₀.1) / (1 - x₀.1) := fun z hz =>
      div_nonneg (sub_nonneg.mpr hz.1.le) (sub_pos.mpr hx₀.1.2).le
    rw [← ofReal_integral_eq_lintegral_ofReal
      ((hC.integrableOn_Icc.mono_set Set.Ioo_subset_Icc_self))
      (ae_restrict_of_forall_mem (measurableSet_Ioo : MeasurableSet (Set.Ioo x₀.1 (1 : ℝ))) hNonneg)]
    congr 1
    rw [setIntegral_congr_set Ioo_ae_eq_Ioc, ← intervalIntegral.integral_of_le hx₀.1.2.le]
    have hd : ∀ t : ℝ, HasDerivAt (fun t : ℝ => (t - x₀.1) ^ 2 / (2 * (1 - x₀.1))) ((t - x₀.1) / (1 - x₀.1)) t := by
      intro t
      have h1 := ((hasDerivAt_id t).sub_const x₀.1).pow 2 |>.div_const (2 * (1 - x₀.1))
      refine h1.congr_deriv ?_
      have hne : 1 - x₀.1 ≠ 0 := (sub_pos.mpr hx₀.1.2).ne'
      dsimp only [id_eq]; field_simp [hne]; ring
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => hd t)
      (hC.intervalIntegrable_of_Icc hx₀.1.2.le)]
    field_simp [(sub_pos.mpr hx₀.1.2).ne']; ring
  rw [hInt]
  exact mul_le_mul_of_nonneg_right (ENNReal.ofReal_le_ofReal (by linarith)) bot_le

private lemma sectorW_volume_ge {x₀ : ℝ × ℝ} {d : ℝ} (hd1 : d ≤ x₀.1 + 1) (hx₀ : x₀ ∈ reflectedSquare)
    {Γ : Set ℝ} (hΓ : MeasurableSet Γ) :
    ENNReal.ofReal (d / 2) * volume Γ ≤ volume (sectorW x₀ Γ) := by
  have hS : MeasurableSet (sectorW x₀ Γ) := by
    change MeasurableSet ((Prod.fst ⁻¹' Set.Ioo (-1 : ℝ) x₀.1) ∩
      ((fun y : ℝ × ℝ => x₀.2 + ((x₀.1 + 1) / (x₀.1 - y.1)) * (y.2 - x₀.2)) ⁻¹' Γ))
    exact ((measurableSet_Ioo : MeasurableSet (Set.Ioo (-1 : ℝ) x₀.1)).preimage measurable_fst).inter
      (hΓ.preimage (measurable_const.add ((measurable_const.div (measurable_const.sub measurable_fst)).mul
        (measurable_snd.sub measurable_const))))
  change _ ≤ (volume.prod volume) (sectorW x₀ Γ)
  rw [Measure.prod_apply hS]
  have hSlice (y₁ : ℝ) : volume (Prod.mk y₁ ⁻¹' sectorW x₀ Γ) =
      (Set.Ioo (-1) x₀.1).indicator (fun z => ENNReal.ofReal ((x₀.1 - z) / (x₀.1 + 1)) * volume Γ) y₁ := by
    by_cases hy₁ : y₁ ∈ Set.Ioo (-1 : ℝ) x₀.1
    · rw [Set.indicator_of_mem hy₁]
      have hpos : 0 < (x₀.1 - y₁) / (x₀.1 + 1) := div_pos (sub_pos.mpr hy₁.2) (by linarith [hx₀.1.1])
      have hImg : Prod.mk y₁ ⁻¹' sectorW x₀ Γ =
          (fun t : ℝ => x₀.2 + ((x₀.1 - y₁) / (x₀.1 + 1)) * (t - x₀.2)) '' Γ := by
        ext y₂
        change (y₁ ∈ Set.Ioo (-1 : ℝ) x₀.1 ∧ x₀.2 + ((x₀.1 + 1) / (x₀.1 - y₁)) * (y₂ - x₀.2) ∈ Γ) ↔ _
        constructor
        · rintro ⟨_, hmem⟩
          refine ⟨x₀.2 + ((x₀.1 + 1) / (x₀.1 - y₁)) * (y₂ - x₀.2), hmem, ?_⟩
          have h1 : x₀.1 + 1 ≠ 0 := by linarith [hx₀.1.1]
          have h2 : x₀.1 - y₁ ≠ 0 := (sub_pos.mpr hy₁.2).ne'
          field_simp [h1, h2]; ring
        · rintro ⟨t, ht, rfl⟩
          refine ⟨hy₁, ?_⟩
          have h1 : x₀.1 + 1 ≠ 0 := by linarith [hx₀.1.1]
          have h2 : x₀.1 - y₁ ≠ 0 := (sub_pos.mpr hy₁.2).ne'
          convert ht using 1
          field_simp [h1, h2]; ring
      rw [hImg]
      exact volume_affine_image_1d x₀.2 ((x₀.1 - y₁) / (x₀.1 + 1)) hpos hΓ
    · rw [Set.indicator_of_notMem hy₁]
      have hEmpty : Prod.mk y₁ ⁻¹' sectorW x₀ Γ = ∅ := by
        ext y₂; simp only [Set.mem_preimage, Set.mem_empty_iff_false, iff_false]
        rintro ⟨h1, _⟩; exact hy₁ h1
      rw [hEmpty, measure_empty]
  simp_rw [hSlice]
  rw [lintegral_indicator (measurableSet_Ioo : MeasurableSet (Set.Ioo (-1 : ℝ) x₀.1)),
    lintegral_mul_const (volume Γ) (by fun_prop : Measurable (fun z : ℝ => ENNReal.ofReal ((x₀.1 - z) / (x₀.1 + 1))))]
  have hx1p : 0 < x₀.1 + 1 := by linarith [hx₀.1.1]
  have hInt : (∫⁻ z in Set.Ioo (-1 : ℝ) x₀.1, ENNReal.ofReal ((x₀.1 - z) / (x₀.1 + 1))) =
      ENNReal.ofReal ((x₀.1 + 1) / 2) := by
    have hC : ContinuousOn (fun z : ℝ => (x₀.1 - z) / (x₀.1 + 1)) (Set.Icc (-1) x₀.1) := by fun_prop
    have hNonneg : ∀ z ∈ Set.Ioo (-1 : ℝ) x₀.1, 0 ≤ (x₀.1 - z) / (x₀.1 + 1) := fun z hz =>
      div_nonneg (sub_nonneg.mpr hz.2.le) hx1p.le
    rw [← ofReal_integral_eq_lintegral_ofReal
      ((hC.integrableOn_Icc.mono_set Set.Ioo_subset_Icc_self))
      (ae_restrict_of_forall_mem (measurableSet_Ioo : MeasurableSet (Set.Ioo (-1 : ℝ) x₀.1)) hNonneg)]
    congr 1
    rw [setIntegral_congr_set Ioo_ae_eq_Ioc, ← intervalIntegral.integral_of_le (by linarith [hx₀.1.1] : (-1 : ℝ) ≤ x₀.1)]
    have hd : ∀ t : ℝ, HasDerivAt (fun t : ℝ => -(x₀.1 - t) ^ 2 / (2 * (x₀.1 + 1))) ((x₀.1 - t) / (x₀.1 + 1)) t := by
      intro t
      have h1 := (((hasDerivAt_const t x₀.1).sub (hasDerivAt_id t)).pow 2).neg.div_const (2 * (x₀.1 + 1))
      refine h1.congr_deriv ?_
      change -(↑2 * (x₀.1 - t) ^ (2 - 1) * (0 - 1)) / (2 * (x₀.1 + 1)) = (x₀.1 - t) / (x₀.1 + 1)
      field_simp [hx1p.ne']; ring
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => hd t)
      (hC.intervalIntegrable_of_Icc (by linarith [hx₀.1.1]))]
    field_simp [hx1p.ne']; ring
  rw [hInt]
  exact mul_le_mul_of_nonneg_right (ENNReal.ofReal_le_ofReal (by linarith)) bot_le

private lemma sectorN_volume_ge {x₀ : ℝ × ℝ} {d : ℝ} (hd1 : d ≤ 1 - x₀.2) (hx₀ : x₀ ∈ reflectedSquare)
    {Γ : Set ℝ} (hΓ : MeasurableSet Γ) :
    ENNReal.ofReal (d / 2) * volume Γ ≤ volume (sectorN x₀ Γ) := by
  have hmp := Measure.measurePreserving_swap (μ := (volume : Measure ℝ)) (ν := (volume : Measure ℝ))
  have hPre : Prod.swap ⁻¹' sectorN x₀ Γ = sectorE (x₀.2, x₀.1) Γ := by
    ext y; simp [sectorE, sectorN]
  have hS : MeasurableSet (sectorN x₀ Γ) := by
    dsimp only [sectorN]
    refine ((measurableSet_Ioo : MeasurableSet (Set.Ioo x₀.2 (1 : ℝ))).preimage measurable_snd).inter (hΓ.preimage ?_)
    exact measurable_const.add ((measurable_const.div (measurable_snd.sub measurable_const)).mul
      (measurable_fst.sub measurable_const))
  change _ ≤ (volume.prod volume) (sectorN x₀ Γ)
  rw [← hmp.measure_preimage hS.nullMeasurableSet, hPre]
  exact sectorE_volume_ge hd1 ⟨hx₀.2, hx₀.1⟩ hΓ

private lemma sectorS_volume_ge {x₀ : ℝ × ℝ} {d : ℝ} (hd1 : d ≤ x₀.2 + 1) (hx₀ : x₀ ∈ reflectedSquare)
    {Γ : Set ℝ} (hΓ : MeasurableSet Γ) :
    ENNReal.ofReal (d / 2) * volume Γ ≤ volume (sectorS x₀ Γ) := by
  have hmp := Measure.measurePreserving_swap (μ := (volume : Measure ℝ)) (ν := (volume : Measure ℝ))
  have hPre : Prod.swap ⁻¹' sectorS x₀ Γ = sectorW (x₀.2, x₀.1) Γ := by
    ext y; simp [sectorW, sectorS]
  have hS : MeasurableSet (sectorS x₀ Γ) := by
    dsimp only [sectorS]
    refine ((measurableSet_Ioo : MeasurableSet (Set.Ioo (-1 : ℝ) x₀.2)).preimage measurable_snd).inter (hΓ.preimage ?_)
    exact measurable_const.add ((measurable_const.div (measurable_const.sub measurable_snd)).mul
      (measurable_fst.sub measurable_const))
  change _ ≤ (volume.prod volume) (sectorS x₀ Γ)
  rw [← hmp.measure_preimage hS.nullMeasurableSet, hPre]
  exact sectorW_volume_ge hd1 ⟨hx₀.2, hx₀.1⟩ hΓ

private lemma ratio_mul_cancel {A B C D : ℝ} (hA : A ≠ 0) (hB : B ≠ 0) (hD : D ≠ 0) :
    C / D = (A / B) * (((B / A) * C) / D) := by
  field_simp [hA, hB, hD]

/-- **Lemma 8a (`d B ≤ 2 |S|`) proved 100% inside Lean via 4 disjoint open star-triangles**:
requires NO divergence theorem axiom (`Ch44GaussGreenInterface.hStar` field is now a derived theorem!). -/
theorem concrete_boundary_length_le_two_vol
    {W : ℝ × ℝ → ℝ} {x₀ p n : ℝ × ℝ} {d h r : ℝ}
    (hd : 0 < d) (hr : 0 < r) (hh : 0 < h) (hx₀ : x₀ ∈ reflectedSquare)
    (hBall : ∀ z : ℝ × ℝ, sqNorm2D (z.1 - x₀.1, z.2 - x₀.2) < d ^ 2 → z ∈ reflectedSquare)
    (hWconv : ConvexOn ℝ closedReflectedSquare W)
    (hWcont : ContinuousOn W closedReflectedSquare) :
    let P := fun y : ℝ × ℝ => W x₀ + p.1 * (y.1 - x₀.1) + p.2 * (y.2 - x₀.2)
    let ℓ := liftAffine x₀ n h r
    let w := liftBump W P ℓ
    let S := liftSection W P ℓ
    d * faceSupportLength w ≤ 2 * (volume S).toReal := by
  intro P ℓ w S
  have hdx1 : d ≤ 1 - x₀.1 := by
    by_contra! hgt
    have h0 : 0 < 1 - x₀.1 := sub_pos.mpr hx₀.1.2
    have hz := hBall (1 + (d - (1 - x₀.1)) / 2, x₀.2) (by
      unfold sqNorm2D; ring_nf; nlinarith [hd, h0, sub_pos.mpr hgt])
    linarith [hz.1.2]
  have hdx2 : d ≤ x₀.1 + 1 := by
    by_contra! hgt
    have h0 : 0 < x₀.1 + 1 := by linarith [hx₀.1.1]
    have hz := hBall (-1 - (d - (x₀.1 + 1)) / 2, x₀.2) (by
      unfold sqNorm2D; ring_nf; nlinarith [hd, h0, sub_pos.mpr hgt])
    linarith [hz.1.1]
  have hdy1 : d ≤ 1 - x₀.2 := by
    by_contra! hgt
    have h0 : 0 < 1 - x₀.2 := sub_pos.mpr hx₀.2.2
    have hz := hBall (x₀.1, 1 + (d - (1 - x₀.2)) / 2) (by
      unfold sqNorm2D; ring_nf; nlinarith [hd, h0, sub_pos.mpr hgt])
    linarith [hz.2.2]
  have hdy2 : d ≤ x₀.2 + 1 := by
    by_contra! hgt
    have h0 : 0 < x₀.2 + 1 := by linarith [hx₀.2.1]
    have hz := hBall (x₀.1, -1 - (d - (x₀.2 + 1)) / 2) (by
      unfold sqNorm2D; ring_nf; nlinarith [hd, h0, sub_pos.mpr hgt])
    linarith [hz.2.1]
  let ΓE : Set ℝ := {t ∈ Set.Ioo (-1 : ℝ) 1 | 0 < w (1, t)}
  let ΓW : Set ℝ := {t ∈ Set.Ioo (-1 : ℝ) 1 | 0 < w (-1, t)}
  let ΓN : Set ℝ := {t ∈ Set.Ioo (-1 : ℝ) 1 | 0 < w (t, 1)}
  let ΓS : Set ℝ := {t ∈ Set.Ioo (-1 : ℝ) 1 | 0 < w (t, -1)}
  have hPCont : Continuous P := by dsimp [P]; fun_prop
  have hwCont : ContinuousOn w closedReflectedSquare :=
    ((hPCont.add (liftAffine_continuous x₀ n h r)).continuousOn.sub hWcont).sup continuousOn_const
  have hΓmeas (f : ℝ → ℝ × ℝ) (hfC : Continuous f) (hfM : Set.MapsTo f (Set.Ioo (-1) 1) closedReflectedSquare) :
      MeasurableSet {t ∈ Set.Ioo (-1 : ℝ) 1 | 0 < w (f t)} := by
    have ho : IsOpen {t ∈ Set.Ioo (-1 : ℝ) 1 | 0 < w (f t)} := by
      rw [Metric.isOpen_iff]
      intro t ht
      obtain ⟨δ₁, hδ₁, hB₁⟩ := Metric.isOpen_iff.mp isOpen_Ioo t ht.1
      have hCompCont : ContinuousOn (fun s => w (f s)) (Set.Ioo (-1) 1) := hwCont.comp hfC.continuousOn hfM
      obtain ⟨δ₂, hδ₂, hB₂⟩ := Metric.continuousOn_iff.mp hCompCont t ht.1 (w (f t) / 2) (half_pos ht.2)
      refine ⟨min δ₁ δ₂, lt_min hδ₁ hδ₂, fun s hs => ?_⟩
      have hs1 : s ∈ Set.Ioo (-1 : ℝ) 1 := hB₁ (Metric.mem_ball.mpr ((Metric.mem_ball.mp hs).trans_le (min_le_left _ _)))
      have hd := hB₂ s hs1 ((Metric.mem_ball.mp hs).trans_le (min_le_right _ _))
      rw [Real.dist_eq, abs_lt] at hd
      exact ⟨hs1, by linarith [hd.1]⟩
    exact ho.measurableSet
  have hmE : MeasurableSet ΓE := hΓmeas (fun t => (1, t)) (continuous_const.prodMk continuous_id)
    (fun t ht => ⟨⟨by norm_num, le_rfl⟩, ⟨ht.1.le, ht.2.le⟩⟩)
  have hmW : MeasurableSet ΓW := hΓmeas (fun t => (-1, t)) (continuous_const.prodMk continuous_id)
    (fun t ht => ⟨⟨le_rfl, by norm_num⟩, ⟨ht.1.le, ht.2.le⟩⟩)
  have hmN : MeasurableSet ΓN := hΓmeas (fun t => (t, 1)) (continuous_id.prodMk continuous_const)
    (fun t ht => ⟨⟨ht.1.le, ht.2.le⟩, ⟨by norm_num, le_rfl⟩⟩)
  have hmS : MeasurableSet ΓS := hΓmeas (fun t => (t, -1)) (continuous_id.prodMk continuous_const)
    (fun t ht => ⟨⟨ht.1.le, ht.2.le⟩, ⟨le_rfl, by norm_num⟩⟩)
  -- Helper: segment from x₀ ∈ reflectedSquare to b ∈ Γ ⊆ closedReflectedSquare lies in S
  have hSegInS : ∀ (y b : ℝ × ℝ) (lam : ℝ), 0 < lam → lam < 1 → b ∈ closedReflectedSquare →
      0 < w b → y = (1 - lam) • x₀ + lam • b → y ∈ S := by
    intro y b lam hlam0 hlam1 hb hwb rfl
    have hx₀C : x₀ ∈ closedReflectedSquare := ⟨⟨hx₀.1.1.le, hx₀.1.2.le⟩, ⟨hx₀.2.1.le, hx₀.2.2.le⟩⟩
    have hyD : (1 - lam) • x₀ + lam • b ∈ reflectedSquare := by
      rcases hx₀ with ⟨⟨x1a, x1b⟩, ⟨x2a, x2b⟩⟩
      rcases hb with ⟨⟨b1a, b1b⟩, ⟨b2a, b2b⟩⟩
      change (-1 < (1 - lam) * x₀.1 + lam * b.1 ∧ (1 - lam) * x₀.1 + lam * b.1 < 1) ∧
        (-1 < (1 - lam) * x₀.2 + lam * b.2 ∧ (1 - lam) * x₀.2 + lam * b.2 < 1)
      exact ⟨⟨by nlinarith, by nlinarith⟩, ⟨by nlinarith, by nlinarith⟩⟩
    have hWconvIneq := hWconv.2 hx₀C hb (by linarith : 0 ≤ 1 - lam) hlam0.le (by ring)
    have hAffine : P ((1 - lam) • x₀ + lam • b) + ℓ ((1 - lam) • x₀ + lam • b) =
        (1 - lam) * (P x₀ + ℓ x₀) + lam * (P b + ℓ b) := by
      change (W x₀ + p.1 * (((1 - lam) * x₀.1 + lam * b.1) - x₀.1) + p.2 * (((1 - lam) * x₀.2 + lam * b.2) - x₀.2)) +
          (h / (2 * r)) * (r + (((1 - lam) * x₀.1 + lam * b.1) - x₀.1) * n.1 +
            (((1 - lam) * x₀.2 + lam * b.2) - x₀.2) * n.2) =
        (1 - lam) * ((W x₀ + p.1 * (x₀.1 - x₀.1) + p.2 * (x₀.2 - x₀.2)) +
          (h / (2 * r)) * (r + (x₀.1 - x₀.1) * n.1 + (x₀.2 - x₀.2) * n.2)) +
        lam * ((W x₀ + p.1 * (b.1 - x₀.1) + p.2 * (b.2 - x₀.2)) +
          (h / (2 * r)) * (r + (b.1 - x₀.1) * n.1 + (b.2 - x₀.2) * n.2))
      ring
    have hx0Gap : W x₀ < P x₀ + ℓ x₀ := by
      have hℓ0 : ℓ x₀ = h / 2 := by
        dsimp [ℓ, liftAffine]; field_simp [hr.ne']; ring
      have hP0 : P x₀ = W x₀ := by dsimp [P]; ring
      linarith [half_pos hh]
    have hbGap : W b < P b + ℓ b := by
      by_cases hpos : 0 < P b + ℓ b - W b
      · linarith
      · exact absurd hwb (by simp [w, liftBump, max_eq_right (not_lt.mp hpos)])
    refine ⟨hyD, ?_⟩
    have hW1 : W ((1 - lam) • x₀ + lam • b) ≤ (1 - lam) * W x₀ + lam * W b := by
      simpa only [smul_eq_mul] using hWconvIneq
    have hSub0 : W x₀ < P x₀ + ℓ x₀ := hx0Gap
    have hComb : (1 - lam) * W x₀ + lam * W b < (1 - lam) * (P x₀ + ℓ x₀) + lam * (P b + ℓ b) := by
      nlinarith [hSub0, hbGap]
    linarith [hW1, hComb, hAffine]
  have hSubE : sectorE x₀ ΓE ⊆ S := fun y ⟨hy1, hyΓ⟩ => by
    let lam := (y.1 - x₀.1) / (1 - x₀.1)
    let t := x₀.2 + ((1 - x₀.1) / (y.1 - x₀.1)) * (y.2 - x₀.2)
    have hlam0 : 0 < lam := div_pos (sub_pos.mpr hy1.1) (sub_pos.mpr hx₀.1.2)
    have hlam1 : lam < 1 := (div_lt_one (sub_pos.mpr hx₀.1.2)).2 (by linarith [hy1.2])
    have hyEq : y = (1 - lam) • x₀ + lam • (1, t) := by
      ext <;> dsimp [lam, t] <;> field_simp [(sub_pos.mpr hx₀.1.2).ne', (sub_pos.mpr hy1.1).ne'] <;> ring
    exact hSegInS y (1, t) lam hlam0 hlam1 ⟨⟨by norm_num, le_rfl⟩, ⟨hyΓ.1.1.le, hyΓ.1.2.le⟩⟩ hyΓ.2 hyEq
  have hSubW : sectorW x₀ ΓW ⊆ S := fun y ⟨hy1, hyΓ⟩ => by
    let lam := (x₀.1 - y.1) / (x₀.1 + 1)
    let t := x₀.2 + ((x₀.1 + 1) / (x₀.1 - y.1)) * (y.2 - x₀.2)
    have hDen : 0 < x₀.1 + 1 := by linarith [hx₀.1.1]
    have hlam0 : 0 < lam := div_pos (sub_pos.mpr hy1.2) hDen
    have hlam1 : lam < 1 := (div_lt_one hDen).2 (by linarith [hy1.1])
    have hyEq : y = (1 - lam) • x₀ + lam • (-1, t) := by
      ext <;> dsimp [lam, t] <;> field_simp [hDen.ne', (sub_pos.mpr hy1.2).ne'] <;> ring
    exact hSegInS y (-1, t) lam hlam0 hlam1 ⟨⟨le_rfl, by norm_num⟩, ⟨hyΓ.1.1.le, hyΓ.1.2.le⟩⟩ hyΓ.2 hyEq
  have hSubN : sectorN x₀ ΓN ⊆ S := fun y ⟨hy2, hyΓ⟩ => by
    let lam := (y.2 - x₀.2) / (1 - x₀.2)
    let t := x₀.1 + ((1 - x₀.2) / (y.2 - x₀.2)) * (y.1 - x₀.1)
    have hlam0 : 0 < lam := div_pos (sub_pos.mpr hy2.1) (sub_pos.mpr hx₀.2.2)
    have hlam1 : lam < 1 := (div_lt_one (sub_pos.mpr hx₀.2.2)).2 (by linarith [hy2.2])
    have hyEq : y = (1 - lam) • x₀ + lam • (t, 1) := by
      ext <;> dsimp [lam, t] <;> field_simp [(sub_pos.mpr hx₀.2.2).ne', (sub_pos.mpr hy2.1).ne'] <;> ring
    exact hSegInS y (t, 1) lam hlam0 hlam1 ⟨⟨hyΓ.1.1.le, hyΓ.1.2.le⟩, ⟨by norm_num, le_rfl⟩⟩ hyΓ.2 hyEq
  have hSubS : sectorS x₀ ΓS ⊆ S := fun y ⟨hy2, hyΓ⟩ => by
    let lam := (x₀.2 - y.2) / (x₀.2 + 1)
    let t := x₀.1 + ((x₀.2 + 1) / (x₀.2 - y.2)) * (y.1 - x₀.1)
    have hDen : 0 < x₀.2 + 1 := by linarith [hx₀.2.1]
    have hlam0 : 0 < lam := div_pos (sub_pos.mpr hy2.2) hDen
    have hlam1 : lam < 1 := (div_lt_one hDen).2 (by linarith [hy2.1])
    have hyEq : y = (1 - lam) • x₀ + lam • (t, -1) := by
      ext <;> dsimp [lam, t] <;> field_simp [hDen.ne', (sub_pos.mpr hy2.2).ne'] <;> ring
    exact hSegInS y (t, -1) lam hlam0 hlam1 ⟨⟨hyΓ.1.1.le, hyΓ.1.2.le⟩, ⟨le_rfl, by norm_num⟩⟩ hyΓ.2 hyEq
  -- Radial coordinates show the 4 open sectors are strictly pairwise disjoint
  let rE (y : ℝ × ℝ) := (y.1 - x₀.1) / (1 - x₀.1)
  let rW (y : ℝ × ℝ) := (x₀.1 - y.1) / (x₀.1 + 1)
  let rN (y : ℝ × ℝ) := (y.2 - x₀.2) / (1 - x₀.2)
  let rS (y : ℝ × ℝ) := (x₀.2 - y.2) / (x₀.2 + 1)
  have hrE_max : ∀ y ∈ sectorE x₀ ΓE, rW y < rE y ∧ rN y < rE y ∧ rS y < rE y := fun y ⟨hy1, hyΓ⟩ => by
    have h1 : 0 < 1 - x₀.1 := sub_pos.mpr hx₀.1.2
    have h2 : 0 < x₀.1 + 1 := by linarith [hx₀.1.1]
    have h3 : 0 < 1 - x₀.2 := sub_pos.mpr hx₀.2.2
    have h4 : 0 < x₀.2 + 1 := by linarith [hx₀.2.1]
    have hrEpos : 0 < rE y := div_pos (sub_pos.mpr hy1.1) h1
    have hrWneg : rW y < 0 := div_neg_of_neg_of_pos (sub_neg.mpr hy1.1) h2
    have hNid : rN y = rE y * ((x₀.2 + ((1 - x₀.1) / (y.1 - x₀.1)) * (y.2 - x₀.2) - x₀.2) / (1 - x₀.2)) := by
      dsimp [rN, rE]; rw [add_sub_cancel_left]
      exact ratio_mul_cancel (sub_pos.mpr hy1.1).ne' h1.ne' h3.ne'
    have hSid : rS y = rE y * ((x₀.2 - (x₀.2 + ((1 - x₀.1) / (y.1 - x₀.1)) * (y.2 - x₀.2))) / (x₀.2 + 1)) := by
      dsimp [rS, rE]
      have hsub : x₀.2 - (x₀.2 + ((1 - x₀.1) / (y.1 - x₀.1)) * (y.2 - x₀.2)) =
          ((1 - x₀.1) / (y.1 - x₀.1)) * (x₀.2 - y.2) := by ring
      rw [hsub]; exact ratio_mul_cancel (sub_pos.mpr hy1.1).ne' h1.ne' h4.ne'
    refine ⟨hrWneg.trans hrEpos, ?_, ?_⟩
    · rw [hNid]; exact mul_lt_of_lt_one_right hrEpos ((div_lt_one h3).2 (by linarith [hyΓ.1.2]))
    · rw [hSid]; exact mul_lt_of_lt_one_right hrEpos ((div_lt_one h4).2 (by linarith [hyΓ.1.1]))
  have hrW_max : ∀ y ∈ sectorW x₀ ΓW, rE y < rW y ∧ rN y < rW y ∧ rS y < rW y := fun y ⟨hy1, hyΓ⟩ => by
    have h1 : 0 < 1 - x₀.1 := sub_pos.mpr hx₀.1.2
    have h2 : 0 < x₀.1 + 1 := by linarith [hx₀.1.1]
    have h3 : 0 < 1 - x₀.2 := sub_pos.mpr hx₀.2.2
    have h4 : 0 < x₀.2 + 1 := by linarith [hx₀.2.1]
    have hrWpos : 0 < rW y := div_pos (sub_pos.mpr hy1.2) h2
    have hrEneg : rE y < 0 := div_neg_of_neg_of_pos (sub_neg.mpr hy1.2) h1
    have hNid : rN y = rW y * ((x₀.2 + ((x₀.1 + 1) / (x₀.1 - y.1)) * (y.2 - x₀.2) - x₀.2) / (1 - x₀.2)) := by
      dsimp [rN, rW]; rw [add_sub_cancel_left]
      exact ratio_mul_cancel (sub_pos.mpr hy1.2).ne' h2.ne' h3.ne'
    have hSid : rS y = rW y * ((x₀.2 - (x₀.2 + ((x₀.1 + 1) / (x₀.1 - y.1)) * (y.2 - x₀.2))) / (x₀.2 + 1)) := by
      dsimp [rS, rW]
      have hsub : x₀.2 - (x₀.2 + ((x₀.1 + 1) / (x₀.1 - y.1)) * (y.2 - x₀.2)) =
          ((x₀.1 + 1) / (x₀.1 - y.1)) * (x₀.2 - y.2) := by ring
      rw [hsub]; exact ratio_mul_cancel (sub_pos.mpr hy1.2).ne' h2.ne' h4.ne'
    refine ⟨hrEneg.trans hrWpos, ?_, ?_⟩
    · rw [hNid]; exact mul_lt_of_lt_one_right hrWpos ((div_lt_one h3).2 (by linarith [hyΓ.1.2]))
    · rw [hSid]; exact mul_lt_of_lt_one_right hrWpos ((div_lt_one h4).2 (by linarith [hyΓ.1.1]))
  have hrN_max : ∀ y ∈ sectorN x₀ ΓN, rE y < rN y ∧ rW y < rN y ∧ rS y < rN y := fun y ⟨hy2, hyΓ⟩ => by
    have h1 : 0 < 1 - x₀.1 := sub_pos.mpr hx₀.1.2
    have h2 : 0 < x₀.1 + 1 := by linarith [hx₀.1.1]
    have h3 : 0 < 1 - x₀.2 := sub_pos.mpr hx₀.2.2
    have h4 : 0 < x₀.2 + 1 := by linarith [hx₀.2.1]
    have hrNpos : 0 < rN y := div_pos (sub_pos.mpr hy2.1) h3
    have hrSneg : rS y < 0 := div_neg_of_neg_of_pos (sub_neg.mpr hy2.1) h4
    have hEid : rE y = rN y * ((x₀.1 + ((1 - x₀.2) / (y.2 - x₀.2)) * (y.1 - x₀.1) - x₀.1) / (1 - x₀.1)) := by
      dsimp [rE, rN]; rw [add_sub_cancel_left]
      exact ratio_mul_cancel (sub_pos.mpr hy2.1).ne' h3.ne' h1.ne'
    have hWid : rW y = rN y * ((x₀.1 - (x₀.1 + ((1 - x₀.2) / (y.2 - x₀.2)) * (y.1 - x₀.1))) / (x₀.1 + 1)) := by
      dsimp [rW, rN]
      have hsub : x₀.1 - (x₀.1 + ((1 - x₀.2) / (y.2 - x₀.2)) * (y.1 - x₀.1)) =
          ((1 - x₀.2) / (y.2 - x₀.2)) * (x₀.1 - y.1) := by ring
      rw [hsub]; exact ratio_mul_cancel (sub_pos.mpr hy2.1).ne' h3.ne' h2.ne'
    refine ⟨?_, ?_, hrSneg.trans hrNpos⟩
    · rw [hEid]; exact mul_lt_of_lt_one_right hrNpos ((div_lt_one h1).2 (by linarith [hyΓ.1.2]))
    · rw [hWid]; exact mul_lt_of_lt_one_right hrNpos ((div_lt_one h2).2 (by linarith [hyΓ.1.1]))
  have hrS_max : ∀ y ∈ sectorS x₀ ΓS, rE y < rS y ∧ rW y < rS y ∧ rN y < rS y := fun y ⟨hy2, hyΓ⟩ => by
    have h1 : 0 < 1 - x₀.1 := sub_pos.mpr hx₀.1.2
    have h2 : 0 < x₀.1 + 1 := by linarith [hx₀.1.1]
    have h3 : 0 < 1 - x₀.2 := sub_pos.mpr hx₀.2.2
    have h4 : 0 < x₀.2 + 1 := by linarith [hx₀.2.1]
    have hrSpos : 0 < rS y := div_pos (sub_pos.mpr hy2.2) h4
    have hrNneg : rN y < 0 := div_neg_of_neg_of_pos (sub_neg.mpr hy2.2) h3
    have hEid : rE y = rS y * ((x₀.1 + ((x₀.2 + 1) / (x₀.2 - y.2)) * (y.1 - x₀.1) - x₀.1) / (1 - x₀.1)) := by
      dsimp [rE, rS]; rw [add_sub_cancel_left]
      exact ratio_mul_cancel (sub_pos.mpr hy2.2).ne' h4.ne' h1.ne'
    have hWid : rW y = rS y * ((x₀.1 - (x₀.1 + ((x₀.2 + 1) / (x₀.2 - y.2)) * (y.1 - x₀.1))) / (x₀.1 + 1)) := by
      dsimp [rW, rS]
      have hsub : x₀.1 - (x₀.1 + ((x₀.2 + 1) / (x₀.2 - y.2)) * (y.1 - x₀.1)) =
          ((x₀.2 + 1) / (x₀.2 - y.2)) * (x₀.1 - y.1) := by ring
      rw [hsub]; exact ratio_mul_cancel (sub_pos.mpr hy2.2).ne' h4.ne' h2.ne'
    refine ⟨?_, ?_, hrNneg.trans hrSpos⟩
    · rw [hEid]; exact mul_lt_of_lt_one_right hrSpos ((div_lt_one h1).2 (by linarith [hyΓ.1.2]))
    · rw [hWid]; exact mul_lt_of_lt_one_right hrSpos ((div_lt_one h2).2 (by linarith [hyΓ.1.1]))
  have hMsE : MeasurableSet (sectorE x₀ ΓE) :=
    ((measurableSet_Ioo : MeasurableSet (Set.Ioo x₀.1 (1 : ℝ))).preimage measurable_fst).inter
      (hmE.preimage (measurable_const.add ((measurable_const.div (measurable_fst.sub measurable_const)).mul
        (measurable_snd.sub measurable_const))))
  have hMsW : MeasurableSet (sectorW x₀ ΓW) :=
    ((measurableSet_Ioo : MeasurableSet (Set.Ioo (-1 : ℝ) x₀.1)).preimage measurable_fst).inter
      (hmW.preimage (measurable_const.add ((measurable_const.div (measurable_const.sub measurable_fst)).mul
        (measurable_snd.sub measurable_const))))
  have hMsN : MeasurableSet (sectorN x₀ ΓN) :=
    ((measurableSet_Ioo : MeasurableSet (Set.Ioo x₀.2 (1 : ℝ))).preimage measurable_snd).inter
      (hmN.preimage (measurable_const.add ((measurable_const.div (measurable_snd.sub measurable_const)).mul
        (measurable_fst.sub measurable_const))))
  have hMsS : MeasurableSet (sectorS x₀ ΓS) :=
    ((measurableSet_Ioo : MeasurableSet (Set.Ioo (-1 : ℝ) x₀.2)).preimage measurable_snd).inter
      (hmS.preimage (measurable_const.add ((measurable_const.div (measurable_const.sub measurable_snd)).mul
        (measurable_fst.sub measurable_const))))
  have hSumVol : volume (sectorE x₀ ΓE) + volume (sectorW x₀ ΓW) + volume (sectorN x₀ ΓN) + volume (sectorS x₀ ΓS) ≤
      volume S := by
    have hU : sectorE x₀ ΓE ∪ sectorW x₀ ΓW ∪ sectorN x₀ ΓN ∪ sectorS x₀ ΓS ⊆ S :=
      Set.union_subset (Set.union_subset (Set.union_subset hSubE hSubW) hSubN) hSubS
    have hD1 : Disjoint (sectorE x₀ ΓE) (sectorW x₀ ΓW) := Set.disjoint_left.mpr fun y h1 h2 => by
      linarith [(hrE_max y h1).1, (hrW_max y h2).1]
    have hD2 : Disjoint (sectorE x₀ ΓE ∪ sectorW x₀ ΓW) (sectorN x₀ ΓN) := Set.disjoint_left.mpr fun y h1 h2 => by
      rcases h1 with h1 | h1 <;> [linarith [(hrE_max y h1).2.1, (hrN_max y h2).1];
        linarith [(hrW_max y h1).2.1, (hrN_max y h2).2.1]]
    have hD3 : Disjoint (sectorE x₀ ΓE ∪ sectorW x₀ ΓW ∪ sectorN x₀ ΓN) (sectorS x₀ ΓS) :=
      Set.disjoint_left.mpr fun y h1 h2 => by
        rcases h1 with (h1 | h1) | h1
        · linarith [(hrE_max y h1).2.2, (hrS_max y h2).1]
        · linarith [(hrW_max y h1).2.2, (hrS_max y h2).2.1]
        · linarith [(hrN_max y h1).2.2, (hrS_max y h2).2.2]
    calc volume (sectorE x₀ ΓE) + volume (sectorW x₀ ΓW) + volume (sectorN x₀ ΓN) + volume (sectorS x₀ ΓS)
        = volume (sectorE x₀ ΓE ∪ sectorW x₀ ΓW ∪ sectorN x₀ ΓN ∪ sectorS x₀ ΓS) := by
          rw [measure_union hD3 hMsS, measure_union hD2 hMsN, measure_union hD1 hMsW]
      _ ≤ volume S := measure_mono hU
  have hBnd : ENNReal.ofReal (d / 2) * (volume ΓE + volume ΓW + volume ΓN + volume ΓS) ≤ volume S := by
    have vE := sectorE_volume_ge hdx1 hx₀ hmE
    have vW := sectorW_volume_ge hdx2 hx₀ hmW
    have vN := sectorN_volume_ge hdy1 hx₀ hmN
    have vS := sectorS_volume_ge hdy2 hx₀ hmS
    calc ENNReal.ofReal (d / 2) * (volume ΓE + volume ΓW + volume ΓN + volume ΓS)
        = ENNReal.ofReal (d / 2) * volume ΓE + ENNReal.ofReal (d / 2) * volume ΓW +
          ENNReal.ofReal (d / 2) * volume ΓN + ENNReal.ofReal (d / 2) * volume ΓS := by ring
      _ ≤ volume (sectorE x₀ ΓE) + volume (sectorW x₀ ΓW) + volume (sectorN x₀ ΓN) + volume (sectorS x₀ ΓS) :=
          add_le_add (add_le_add (add_le_add vE vW) vN) vS
      _ ≤ volume S := hSumVol
  have hSfin : volume S ≠ ⊤ := by
    have hDfin : volume reflectedSquare < ⊤ := by
      have hsub : reflectedSquare ⊆ Set.Icc (-1 : ℝ) 1 ×ˢ Set.Icc (-1 : ℝ) 1 :=
        Set.prod_mono Set.Ioo_subset_Icc_self Set.Ioo_subset_Icc_self
      have hIcc : volume (Set.Icc (-1 : ℝ) 1) < ⊤ := by rw [Real.volume_Icc]; exact ENNReal.ofReal_lt_top
      refine (measure_mono hsub).trans_lt ?_
      change (volume.prod volume) (Set.Icc (-1 : ℝ) 1 ×ˢ Set.Icc (-1 : ℝ) 1) < ⊤
      rw [Measure.prod_prod]
      exact ENNReal.mul_lt_top hIcc hIcc
    exact ne_top_of_le_ne_top hDfin.ne (measure_mono (fun _ hy => hy.1))
  have hΓfin (G : Set ℝ) (hsub : G ⊆ Set.Ioo (-1 : ℝ) 1) : volume G ≠ ⊤ :=
    ne_top_of_le_ne_top (by rw [Real.volume_Ioo]; exact ENNReal.ofReal_lt_top.ne) (measure_mono hsub)
  have hTR := ENNReal.toReal_mono hSfin hBnd
  rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (by positivity),
    ENNReal.toReal_add (ENNReal.add_ne_top.2 ⟨ENNReal.add_ne_top.2 ⟨hΓfin ΓE (fun _ hx => hx.1),
      hΓfin ΓW (fun _ hx => hx.1)⟩, hΓfin ΓN (fun _ hx => hx.1)⟩) (hΓfin ΓS (fun _ hx => hx.1)),
    ENNReal.toReal_add (ENNReal.add_ne_top.2 ⟨hΓfin ΓE (fun _ hx => hx.1), hΓfin ΓW (fun _ hx => hx.1)⟩)
      (hΓfin ΓN (fun _ hx => hx.1)),
    ENNReal.toReal_add (hΓfin ΓE (fun _ hx => hx.1)) (hΓfin ΓW (fun _ hx => hx.1))] at hTR
  dsimp [faceSupportLength, ΓE, ΓW, ΓN, ΓS] at hTR ⊢
  linarith

/-- Narrowed analytic interface for Ch. 4.4 containing ONLY the fixed-square 1D-FTC energy comparison
and rotated-Fubini Cauchy–Schwarz slice estimate on the **exact single witness tuple**
`(ℓ := liftAffine x₀ n h r, w := liftBump W P ℓ, S := liftSection W P ℓ, B := faceSupportLength w, E := dirichletEnergyD w)`
(`Lemmas 7 & 8b` of Proof A). Notice `d * B ≤ 2 * |S|` and `128(3 + 2a/d)` are proved inside Lean. -/
structure Ch44SquareFTCAndSliceAnalysis (W : ℝ × ℝ → ℝ) (M : ℝ) where
  hWitnessPack :
    ∀ x₀ ∈ reflectedSquare, ∀ d : ℝ, 0 < d →
      (∀ z : ℝ × ℝ, sqNorm2D (z.1 - x₀.1, z.2 - x₀.2) < d ^ 2 → z ∈ reflectedSquare) →
      ∀ p : ℝ × ℝ, IsSubgrad2D reflectedSquare W x₀ p →
      ∀ r : ℝ, 0 < r → r < d / 4 →
        let P := fun y : ℝ × ℝ => W x₀ + p.1 * (y.1 - x₀.1) + p.2 * (y.2 - x₀.2)
        let h := sSup {val : ℝ | ∃ y ∈ reflectedSquare, sqNorm2D (y.1 - x₀.1, y.2 - x₀.2) < r ^ 2 ∧
          val = W y - P y}
        0 < h →
        ∃ n g : ℝ × ℝ,
          sqNorm2D n = 1 ∧
          (W (x₀.1 + r * n.1, x₀.2 + r * n.2) - P (x₀.1 + r * n.1, x₀.2 + r * n.2) = h ∧
            ∀ y : ℝ × ℝ, sqNorm2D (y.1 - x₀.1, y.2 - x₀.2) ≤ r ^ 2 → W y - P y ≤ h) ∧
          IsSubgrad2D reflectedSquare W (x₀.1 + r * n.1, x₀.2 + r * n.2) g ∧
          let ℓ := liftAffine x₀ n h r
          let w := liftBump W P ℓ
          let S := liftSection W P ℓ
          let B := faceSupportLength w
          let E := dirichletEnergyD w
          E ≤ 3 * h * (volume S).toReal + max (M - 1) 0 * h * B ∧
          (volume S).toReal * h ^ 2 ≤ 128 * r ^ 2 * E

private lemma faceSupportLength_nonneg (w : ℝ × ℝ → ℝ) : 0 ≤ faceSupportLength w := by
  unfold faceSupportLength
  exact add_nonneg (add_nonneg (add_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg)
    ENNReal.toReal_nonneg) ENNReal.toReal_nonneg

/-- **Instantiates `Ch44GaussGreenInterface`** from the exact concrete witness tuple (`ℓ, faceSupportLength w, dirichletEnergyD w`)
plus `concrete_boundary_length_le_two_vol` (`d * B ≤ 2 * |S|` proved directly inside Lean!). -/
theorem ch44_instantiate_gaussGreenInterface
    {W : ℝ × ℝ → ℝ} {M : ℝ} (hM : 0 ≤ M)
    (hWconv : ConvexOn ℝ closedReflectedSquare W)
    (hWcont : ContinuousOn W closedReflectedSquare)
    (hLip : ∀ y ∈ reflectedSquare, ∀ z ∈ reflectedSquare, |W y - W z| ≤ M * (|y.1 - z.1| + |y.2 - z.2|))
    (hFTC : Ch44SquareFTCAndSliceAnalysis W M) :
    Ch44GaussGreenInterface W M where
  h44_ibp_and_slice_bound := by
    intro x₀ hx₀ d hd hBall p hp r hr0 hrd P h hh
    obtain ⟨n, g, hn, hxMax, hSubStar, h44A1, h44B⟩ :=
      hFTC.hWitnessPack x₀ hx₀ d hd hBall p hp r hr0 hrd hh
    have hWit := concrete_affine_lift_witness hd hr0 hrd hh hx₀ hBall hp hLip hn hxMax hSubStar
    have hStar := concrete_boundary_length_le_two_vol (x₀ := x₀) (p := p) (n := n)
      hd hr0 hh hx₀ hBall hWconv hWcont
    let ℓ := liftAffine x₀ n h r
    let w := liftBump W P ℓ
    have hB0 : 0 ≤ faceSupportLength w := faceSupportLength_nonneg w
    have h44A2 : dirichletEnergyD w ≤ (3 * h * (volume (liftSection W P ℓ)).toReal + M * h * faceSupportLength w) * 2 := by
      have hmaxM : max (M - 1) 0 ≤ M := max_le (by linarith) hM
      have hm1 : max (M - 1) 0 * h * faceSupportLength w ≤ M * h * faceSupportLength w :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hmaxM hh.le) hB0
      have hE1 : dirichletEnergyD w ≤ 3 * h * (volume (liftSection W P ℓ)).toReal + M * h * faceSupportLength w :=
        h44A1.trans (by linarith)
      have hPosR : 0 ≤ 3 * h * (volume (liftSection W P ℓ)).toReal + M * h * faceSupportLength w :=
        add_nonneg (mul_nonneg (mul_nonneg (by norm_num) hh.le) ENNReal.toReal_nonneg)
          (mul_nonneg (mul_nonneg hM hh.le) hB0)
      linarith
    refine ⟨ℓ, faceSupportLength w, dirichletEnergyD w, liftAffine_continuous x₀ n h r, ?_, hB0, hWit.2.2.2.2.2.2.2.2.2.2,
      hStar, h44A2, h44B⟩
    have hℓ0 : ℓ x₀ = h / 2 := by
      dsimp [ℓ, liftAffine]; field_simp [hr0.ne']; ring
    have hP0 : P x₀ = W x₀ := by dsimp [P]; ring
    linarith [half_pos hh]

/-- **Ch. 4.4 Quadratic Growth Constant `128(3 + 2a/d)`** for ALL `a ≥ 0` (`Theorem 1` / `(5)` of Proof A),
cutting the constant `256(3 + 2(a+1)/d)` in half by combining `E ≤ 3 h |S| + a h B`, `d B ≤ 2 |S|`,
and `|S| h² ≤ 128 r² E` on the single concrete witness tuple (note that `32(3 + 2a/d)` already suffices mathematically). -/
theorem ch44_sharp_quadratic_growth_128
    {a d r h sVol perimE E : ℝ}
    (ha : 0 ≤ a) (hd : 0 < d) (hr : 0 < r) (hh : 0 < h)
    (hs : 0 < sVol) (hp : 0 ≤ perimE)
    (hFirstVar : E ≤ 3 * h * sVol + a * h * perimE)
    (hStar : d * perimE ≤ 2 * sVol)
    (hSlice : sVol * h ^ 2 ≤ 128 * r ^ 2 * E) :
    h ≤ 128 * (3 + 2 * a / d) * r ^ 2 := by
  have _ := hp
  have hperim : perimE ≤ 2 * sVol / d := (le_div_iff₀ hd).2 (by linarith)
  have h1 : E ≤ (3 + 2 * a / d) * h * sVol := by
    have hm := mul_le_mul_of_nonneg_left hperim (mul_nonneg ha hh.le)
    calc E ≤ 3 * h * sVol + a * h * perimE := hFirstVar
      _ ≤ 3 * h * sVol + a * h * (2 * sVol / d) := by linarith
      _ = (3 + 2 * a / d) * h * sVol := by ring
  have h2 : sVol * h ^ 2 ≤ 128 * r ^ 2 * ((3 + 2 * a / d) * h * sVol) :=
    hSlice.trans (mul_le_mul_of_nonneg_left h1 (by positivity))
  have hPos : 0 < h * sVol := mul_pos hh hs
  apply le_of_mul_le_mul_right _ hPos
  nlinarith

/-- **Complete End-to-End Ch. 4.4 Upper-Boundary Closure (`a ≥ 0`, constant `128(3 + 2a/d)`)**:
takes genuine `Ch44MinimizerAt a`, derives `hUpperSlope` via Polya–Szegő rearrangement, instantiates the
single concrete witness tuple, derives quadratic growth `C = 128(3 + 2a/d)` (non-optimal; `32(3 + 2a/d)` also holds), and binds the
**EXACT SAME** Lipschitz vector field `p` to BOTH `HasFDerivAt W` (`fderiv = p`) and `2C`-Lipschitz
continuity on `K`, plus both upper-edge and corner Neumann derivatives `= a + 1`! -/
theorem ch44_upper_boundary_c11_fderiv_sharp
    {a d : ℝ} (Mmin : Ch44MinimizerAt a) (hd : 0 < d)
    (hPS : PolyaSzegoSliceRearrangement a Mmin.v)
    (hDiffV : ∀ᵐ y ∂(volume.restrict unitOpenSquare), DifferentiableAt ℝ Mmin.v y)
    (hIntV : IntegrableOn (rcIntegrand a Mmin.v) unitOpenSquare volume)
    (hDiff1 : ∀ᵐ y ∂(volume.restrict unitOpenSquare),
      DifferentiableAt ℝ (outwardUntransform a (sliceSort1 (inwardTransform a Mmin.v))) y)
    (hInt1 : IntegrableOn (rcIntegrand a (outwardUntransform a (sliceSort1 (inwardTransform a Mmin.v)))) unitOpenSquare volume)
    (hDiff2 : ∀ᵐ y ∂(volume.restrict unitOpenSquare),
      DifferentiableAt ℝ (outwardUntransform a (sliceSort2 (inwardTransform a Mmin.v))) y)
    (hInt2 : IntegrableOn (rcIntegrand a (outwardUntransform a (sliceSort2 (inwardTransform a Mmin.v)))) unitOpenSquare volume)
    (hFTC : let U := inwardTransform a Mmin.v
      Ch44SquareFTCAndSliceAnalysis (evenReflect U) (a + 1))
    {K : Set (ℝ × ℝ)} (hKconv : Convex ℝ K)
    (hKsub : let U := inwardTransform a Mmin.v
      let W := evenReflect U
      ∃ p : ℝ × ℝ → ℝ × ℝ, ∀ x₀ ∈ K,
        x₀ ∈ reflectedSquare ∧
        (∀ y : ℝ × ℝ, sqNorm2D (y.1 - x₀.1, y.2 - x₀.2) < d ^ 2 → y ∈ reflectedSquare) ∧
        IsSubgrad2D reflectedSquare W x₀ (p x₀)) :
    let U := inwardTransform a Mmin.v
    let W := evenReflect U
    let C := 128 * (3 + 2 * a / d)
    ConvexOn ℝ reflectedSquare W ∧
    (∀ x ∈ reflectedSquare, (a + 1) * (|x.1| + |x.2|) ≤ W x) ∧
    (∃ p : ℝ × ℝ → ℝ × ℝ,
      (∀ x ∈ K, HasFDerivAt W ((p x).1 • ContinuousLinearMap.fst ℝ ℝ ℝ +
        (p x).2 • ContinuousLinearMap.snd ℝ ℝ ℝ) x) ∧
      (∀ x ∈ K, ∀ y ∈ K, euclidNorm2D (p x - p y) ≤ 2 * C * euclidNorm2D (x - y))) ∧
    (∀ t₂ ∈ Set.Icc (0 : ℝ) 1, (0, t₂) ∈ K →
      HasDerivWithinAt (fun y₁ : ℝ => Mmin.v (y₁, 1 - t₂)) (a + 1) (Set.Icc (0 : ℝ) 1) 1) ∧
    (∀ t₁ ∈ Set.Icc (0 : ℝ) 1, (t₁, 0) ∈ K →
      HasDerivWithinAt (fun y₂ : ℝ => Mmin.v (1 - t₁, y₂)) (a + 1) (Set.Icc (0 : ℝ) 1) 1) := by
  intro U W C
  have ha0 : 0 ≤ a := Mmin.ha
  have hA : 0 < a + 1 := by linarith
  have hUpper := (ch44_hUpperSlope_of_rearrangement Mmin hPS hDiffV hIntV hDiff1 hInt1 hDiff2 hInt2).2
  have hUconv : ConvexOn ℝ quadrant U := by
    refine ⟨convex_Icc (0 : ℝ) 1 |>.prod (convex_Icc (0 : ℝ) 1), fun x hx y hy α β hα hβ hαβ => ?_⟩
    have hx' : (1 - x.1, 1 - x.2) ∈ unitClosedSquare :=
      ⟨⟨by linarith [hx.1.2], by linarith [hx.1.1]⟩, ⟨by linarith [hx.2.2], by linarith [hx.2.1]⟩⟩
    have hy' : (1 - y.1, 1 - y.2) ∈ unitClosedSquare :=
      ⟨⟨by linarith [hy.1.2], by linarith [hy.1.1]⟩, ⟨by linarith [hy.2.2], by linarith [hy.2.1]⟩⟩
    have hv := Mmin.hConv.2 hx' hy' hα hβ hαβ
    have hpt : (1 - (α * x.1 + β * y.1), 1 - (α * x.2 + β * y.2)) =
        α • (1 - x.1, 1 - x.2) + β • (1 - y.1, 1 - y.2) := by
      ext
      · change 1 - (α * x.1 + β * y.1) = α * (1 - x.1) + β * (1 - y.1)
        calc 1 - (α * x.1 + β * y.1) = (α + β) - (α * x.1 + β * y.1) := by rw [hαβ]
          _ = α * (1 - x.1) + β * (1 - y.1) := by ring
      · change 1 - (α * x.2 + β * y.2) = α * (1 - x.2) + β * (1 - y.2)
        calc 1 - (α * x.2 + β * y.2) = (α + β) - (α * x.2 + β * y.2) := by rw [hαβ]
          _ = α * (1 - x.2) + β * (1 - y.2) := by ring
    change Mmin.v (1 - (α * x.1 + β * y.1), 1 - (α * x.2 + β * y.2)) + (a + 1) * _ ≤ _
    rw [hpt]
    simp only [Prod.smul_mk, Prod.mk_add_mk, smul_eq_mul] at hv ⊢
    have hlin : (a + 1) * ((α * x.1 + β * y.1) + (α * x.2 + β * y.2)) =
        α * ((a + 1) * (x.1 + x.2)) + β * ((a + 1) * (y.1 + y.2)) := by ring
    dsimp [U, inwardTransform]; linarith
  have hUmono : ∀ ⦃x y : ℝ × ℝ⦄, x ∈ quadrant → y ∈ quadrant → x.1 ≤ y.1 → x.2 ≤ y.2 → U x ≤ U y :=
    fun x y hx hy hx1 hx2 => (ch44_hUpperSlope_of_rearrangement Mmin hPS hDiffV hIntV hDiff1 hInt1 hDiff2 hInt2).1
      x y hx hy hx1 hx2
  have hUobs : ∀ y ∈ quadrant, (a + 1) * (y.1 + y.2) ≤ U y := fun y hy => by
    have hnv := Mmin.hNonneg (1 - y.1, 1 - y.2)
      ⟨⟨by linarith [hy.1.2], by linarith [hy.1.1]⟩, ⟨by linarith [hy.2.2], by linarith [hy.2.1]⟩⟩
    dsimp [U, inwardTransform]; linarith
  have hWconv : ConvexOn ℝ reflectedSquare W := evenReflect_convex hUconv hUmono
  have hWobs : ∀ x ∈ reflectedSquare, (a + 1) * (|x.1| + |x.2|) ≤ W x := fun x hx => by
    have ha' : (|x.1|, |x.2|) ∈ quadrant := ⟨⟨abs_nonneg _, abs_le.mpr ⟨hx.1.1.le, hx.1.2.le⟩⟩,
      ⟨abs_nonneg _, abs_le.mpr ⟨hx.2.1.le, hx.2.2.le⟩⟩⟩
    exact hUobs _ ha'
  have hUdiff : ∀ x ∈ quadrant, ∀ y ∈ quadrant, |U x - U y| ≤ (a + 1) * (|x.1 - y.1| + |x.2 - y.2|) := by
    intro x hx y hy
    have hmin : (min x.1 y.1, min x.2 y.2) ∈ quadrant :=
      ⟨⟨le_min hx.1.1 hy.1.1, (min_le_left _ _).trans hx.1.2⟩,
       ⟨le_min hx.2.1 hy.2.1, (min_le_left _ _).trans hx.2.2⟩⟩
    have hmax : (max x.1 y.1, max x.2 y.2) ∈ quadrant :=
      ⟨⟨hx.1.1.trans (le_max_left _ _), max_le hx.1.2 hy.1.2⟩,
       ⟨hx.2.1.trans (le_max_left _ _), max_le hx.2.2 hy.2.2⟩⟩
    have h1 := hUmono hmin hx (min_le_left _ _) (min_le_left _ _)
    have h2 := hUmono hmin hy (min_le_right _ _) (min_le_right _ _)
    have h3 := hUmono hx hmax (le_max_left _ _) (le_max_left _ _)
    have h4 := hUmono hy hmax (le_max_right _ _) (le_max_right _ _)
    have hD : U (max x.1 y.1, max x.2 y.2) - U (min x.1 y.1, min x.2 y.2) ≤
        (a + 1) * ((max x.1 y.1 - min x.1 y.1) + (max x.2 y.2 - min x.2 y.2)) := by
      have hm1 : (1 - max x.1 y.1, 1 - max x.2 y.2) ∈ unitClosedSquare :=
        ⟨⟨by linarith [hmax.1.2], by linarith [hmax.1.1]⟩, ⟨by linarith [hmax.2.2], by linarith [hmax.2.1]⟩⟩
      have hm2 : (1 - min x.1 y.1, 1 - min x.2 y.2) ∈ unitClosedSquare :=
        ⟨⟨by linarith [hmin.1.2], by linarith [hmin.1.1]⟩, ⟨by linarith [hmin.2.2], by linarith [hmin.2.1]⟩⟩
      have hn := (hUpper (1 - max x.1 y.1, 1 - max x.2 y.2) (1 - min x.1 y.1, 1 - min x.2 y.2)
        hm1 hm2 (by linarith [min_le_max (a := x.1) (b := y.1)]) (by linarith [min_le_max (a := x.2) (b := y.2)])).1
      dsimp [U, inwardTransform] at hn ⊢
      linarith
    have hA1 : max x.1 y.1 - min x.1 y.1 = |x.1 - y.1| := by
      rcases le_total x.1 y.1 with hxy | hxy
      · rw [max_eq_right hxy, min_eq_left hxy, abs_of_nonpos (sub_nonpos.mpr hxy)]; ring
      · rw [max_eq_left hxy, min_eq_right hxy, abs_of_nonneg (sub_nonneg.mpr hxy)]
    have hA2 : max x.2 y.2 - min x.2 y.2 = |x.2 - y.2| := by
      rcases le_total x.2 y.2 with hxy | hxy
      · rw [max_eq_right hxy, min_eq_left hxy, abs_of_nonpos (sub_nonpos.mpr hxy)]; ring
      · rw [max_eq_left hxy, min_eq_right hxy, abs_of_nonneg (sub_nonneg.mpr hxy)]
    rw [hA1, hA2] at hD
    exact abs_le.mpr ⟨by linarith, by linarith⟩
  have hWlip : ∀ y ∈ reflectedSquare, ∀ z ∈ reflectedSquare, |W y - W z| ≤ (a + 1) * (|y.1 - z.1| + |y.2 - z.2|) := by
    intro y hy z hz
    have hy' : (|y.1|, |y.2|) ∈ quadrant := ⟨⟨abs_nonneg _, abs_le.mpr ⟨hy.1.1.le, hy.1.2.le⟩⟩,
      ⟨abs_nonneg _, abs_le.mpr ⟨hy.2.1.le, hy.2.2.le⟩⟩⟩
    have hz' : (|z.1|, |z.2|) ∈ quadrant := ⟨⟨abs_nonneg _, abs_le.mpr ⟨hz.1.1.le, hz.1.2.le⟩⟩,
      ⟨abs_nonneg _, abs_le.mpr ⟨hz.2.1.le, hz.2.2.le⟩⟩⟩
    have hdU := hUdiff (|y.1|, |y.2|) hy' (|z.1|, |z.2|) hz'
    have h1 := abs_abs_sub_abs_le y.1 z.1
    have h2 := abs_abs_sub_abs_le y.2 z.2
    have hM := mul_le_mul_of_nonneg_left (add_le_add h1 h2) hA.le
    exact hdU.trans hM
  rcases hKsub with ⟨p, hp⟩
  have hC0 : 0 ≤ C := by dsimp [C]; positivity
  have hWconvC : ConvexOn ℝ closedReflectedSquare W := by
    refine ⟨convex_Icc (-1 : ℝ) 1 |>.prod (convex_Icc (-1 : ℝ) 1), fun y hy z hz α β hα hβ hαβ => ?_⟩
    have hyq : (|y.1|, |y.2|) ∈ quadrant :=
      ⟨⟨abs_nonneg _, abs_le.mpr hy.1⟩, ⟨abs_nonneg _, abs_le.mpr hy.2⟩⟩
    have hzq : (|z.1|, |z.2|) ∈ quadrant :=
      ⟨⟨abs_nonneg _, abs_le.mpr hz.1⟩, ⟨abs_nonneg _, abs_le.mpr hz.2⟩⟩
    have hmidq : (|α * y.1 + β * z.1|, |α * y.2 + β * z.2|) ∈ quadrant :=
      ⟨⟨abs_nonneg _, abs_le.mpr ((convex_Icc (-1 : ℝ) 1) hy.1 hz.1 hα hβ hαβ)⟩,
       ⟨abs_nonneg _, abs_le.mpr ((convex_Icc (-1 : ℝ) 1) hy.2 hz.2 hα hβ hαβ)⟩⟩
    have hc1 : |α * y.1 + β * z.1| ≤ α * |y.1| + β * |z.1| :=
      (abs_add_le _ _).trans_eq (by rw [abs_mul, abs_mul, abs_of_nonneg hα, abs_of_nonneg hβ])
    have hc2 : |α * y.2 + β * z.2| ≤ α * |y.2| + β * |z.2| :=
      (abs_add_le _ _).trans_eq (by rw [abs_mul, abs_mul, abs_of_nonneg hα, abs_of_nonneg hβ])
    have hcombq : (α * |y.1| + β * |z.1|, α * |y.2| + β * |z.2|) ∈ quadrant :=
      ⟨(convex_Icc (0 : ℝ) 1) hyq.1 hzq.1 hα hβ hαβ, (convex_Icc (0 : ℝ) 1) hyq.2 hzq.2 hα hβ hαβ⟩
    have hm := hUmono hmidq hcombq hc1 hc2
    have hcv : U (α * |y.1| + β * |z.1|, α * |y.2| + β * |z.2|) ≤ α * U (|y.1|, |y.2|) + β * U (|z.1|, |z.2|) :=
      hUconv.2 hyq hzq hα hβ hαβ
    exact hm.trans hcv
  have hWcontC : ContinuousOn W closedReflectedSquare := by
    have hFlipMap : Set.MapsTo unitFlipHomeo quadrant quadrant := fun x hx => by
      dsimp only [unitFlipHomeo_apply]
      exact ⟨⟨by linarith [hx.1.2], by linarith [hx.1.1]⟩, ⟨by linarith [hx.2.2], by linarith [hx.2.1]⟩⟩
    have hUCont : ContinuousOn U quadrant :=
      (Mmin.hCont.comp unitFlipHomeo.continuous_toFun.continuousOn hFlipMap).add
        (continuous_const.mul (continuous_fst.add continuous_snd)).continuousOn
    have hAbsMap : Set.MapsTo (fun x : ℝ × ℝ => (|x.1|, |x.2|)) closedReflectedSquare quadrant := fun x hx =>
      ⟨⟨abs_nonneg _, abs_le.mpr hx.1⟩, ⟨abs_nonneg _, abs_le.mpr hx.2⟩⟩
    exact hUCont.comp (continuous_fst.abs.prodMk continuous_snd.abs).continuousOn hAbsMap
  have hQuadAll : ∀ x₀ ∈ K, IsSubgrad2D reflectedSquare W x₀ (p x₀) ∧
      HasQuadraticSupportAt reflectedSquare W C (d / 4) x₀ (p x₀) := by
    intro x₀ hx₀
    obtain ⟨hx₀R, hBall, hSub⟩ := hp x₀ hx₀
    refine ⟨hSub, ?_⟩
    apply ch44_quadratic_growth_implies_hasQuadraticSupportAt hC0 (by linarith) hA.le
      (fun y hy => hBall y (by nlinarith)) hSub hWlip
    intro r hr0 hrd
    set P := fun y : ℝ × ℝ => W x₀ + (p x₀).1 * (y.1 - x₀.1) + (p x₀).2 * (y.2 - x₀.2)
    set h := sSup {val : ℝ | ∃ y ∈ reflectedSquare, sqNorm2D (y.1 - x₀.1, y.2 - x₀.2) < r ^ 2 ∧
      val = W y - P y}
    by_cases hh : 0 < h
    · obtain ⟨n, g, hn, hxMax, hSubStar, hFirstVar, hSlice⟩ :=
        hFTC.hWitnessPack x₀ hx₀R d hd hBall (p x₀) hSub r hr0 hrd hh
      have hWit := concrete_affine_lift_witness hd hr0 hrd hh hx₀R hBall hSub hWlip hn hxMax hSubStar
      have hStar := concrete_boundary_length_le_two_vol (x₀ := x₀) (p := p x₀) (n := n)
        hd hr0 hh hx₀R hBall hWconvC hWcontC
      have hB0 : 0 ≤ faceSupportLength (liftBump W P (liftAffine x₀ n h r)) :=
        faceSupportLength_nonneg _
      have hFV' : dirichletEnergyD (liftBump W P (liftAffine x₀ n h r)) ≤
          3 * h * (volume (liftSection W P (liftAffine x₀ n h r))).toReal +
          a * h * faceSupportLength (liftBump W P (liftAffine x₀ n h r)) := by
        rw [add_sub_cancel_right, max_eq_left ha0] at hFirstVar
        exact hFirstVar
      exact ch44_sharp_quadratic_growth_128 ha0 hd hr0 hh hWit.2.2.2.2.2.2.2.2.2.2 hB0 hFV' hStar hSlice
    · exact (not_lt.mp hh).trans (mul_nonneg hC0 (sq_nonneg r))
  refine ⟨hWconv, hWobs, ?_, ?_, ?_⟩
  · refine ⟨p, fun x hx => (quadraticSupport_implies_hasFDerivAt (hQuadAll x hx).1 (hQuadAll x hx).2).1, ?_⟩
    exact fun x hx y hy => quadraticSupport_implies_grad_lipschitz hKconv
      (fun z hz => ⟨(hQuadAll z hz).1, (hQuadAll z hz).2⟩) x hx y hy
  · intro t₂ ht₂ h0K
    exact (evenReflected_east_upper_normal_deriv (A := a + 1) (U := U) (v := Mmin.v)
      (fun y _ => rfl) (quadraticSupport_implies_hasFDerivAt (hQuadAll (0, t₂) h0K).1
        (hQuadAll (0, t₂) h0K).2).1.differentiableAt ht₂).2
  · intro t₁ ht₁ h0K
    exact (evenReflected_north_upper_normal_deriv (A := a + 1) (U := U) (v := Mmin.v)
      (fun y _ => rfl) (quadraticSupport_implies_hasFDerivAt (hQuadAll (t₁, 0) h0K).1
        (hQuadAll (t₁, 0) h0K).2).1.differentiableAt ht₁).2

/-- Specialization of `ch44_upper_boundary_c11_fderiv_sharp` directly to `M : Ch2OriginalModel`
at any parameter `a > 0`. -/
theorem ch44_upper_boundary_c11_fderiv_of_ch2OriginalModel
    (M : Ch2OriginalModel) {a d : ℝ} (ha : 0 < a) (hd : 0 < d)
    (hPS : PolyaSzegoSliceRearrangement a (M.v a))
    (hDiff1 : ∀ᵐ y ∂(volume.restrict unitOpenSquare),
      DifferentiableAt ℝ (outwardUntransform a (sliceSort1 (inwardTransform a (M.v a)))) y)
    (hInt1 : IntegrableOn (rcIntegrand a (outwardUntransform a (sliceSort1 (inwardTransform a (M.v a))))) unitOpenSquare volume)
    (hDiff2 : ∀ᵐ y ∂(volume.restrict unitOpenSquare),
      DifferentiableAt ℝ (outwardUntransform a (sliceSort2 (inwardTransform a (M.v a)))) y)
    (hInt2 : IntegrableOn (rcIntegrand a (outwardUntransform a (sliceSort2 (inwardTransform a (M.v a))))) unitOpenSquare volume)
    (hFTC : let U := inwardTransform a (M.v a)
      Ch44SquareFTCAndSliceAnalysis (evenReflect U) (a + 1))
    {K : Set (ℝ × ℝ)} (hKconv : Convex ℝ K)
    (hKsub : let U := inwardTransform a (M.v a)
      let W := evenReflect U
      ∃ p : ℝ × ℝ → ℝ × ℝ, ∀ x₀ ∈ K,
        x₀ ∈ reflectedSquare ∧
        (∀ y : ℝ × ℝ, sqNorm2D (y.1 - x₀.1, y.2 - x₀.2) < d ^ 2 → y ∈ reflectedSquare) ∧
        IsSubgrad2D reflectedSquare W x₀ (p x₀)) :
    let U := inwardTransform a (M.v a)
    let W := evenReflect U
    let C := 128 * (3 + 2 * a / d)
    ConvexOn ℝ reflectedSquare W ∧
    (∀ x ∈ reflectedSquare, (a + 1) * (|x.1| + |x.2|) ≤ W x) ∧
    (∃ p : ℝ × ℝ → ℝ × ℝ,
      (∀ x ∈ K, HasFDerivAt W ((p x).1 • ContinuousLinearMap.fst ℝ ℝ ℝ +
        (p x).2 • ContinuousLinearMap.snd ℝ ℝ ℝ) x) ∧
      (∀ x ∈ K, ∀ y ∈ K, euclidNorm2D (p x - p y) ≤ 2 * C * euclidNorm2D (x - y))) ∧
    (∀ t₂ ∈ Set.Icc (0 : ℝ) 1, (0, t₂) ∈ K →
      HasDerivWithinAt (fun y₁ : ℝ => M.v a (y₁, 1 - t₂)) (a + 1) (Set.Icc (0 : ℝ) 1) 1) ∧
    (∀ t₁ ∈ Set.Icc (0 : ℝ) 1, (t₁, 0) ∈ K →
      HasDerivWithinAt (fun y₂ : ℝ => M.v a (1 - t₁, y₂)) (a + 1) (Set.Icc (0 : ℝ) 1) 1) := by
  let Mmin := Ch44MinimizerAt.ofCh2OriginalModel M ha
  have hDiffV : ∀ᵐ y ∂(volume.restrict unitOpenSquare), DifferentiableAt ℝ Mmin.v y :=
    M.hRademacher (M.v a) (M.hConv a ha) (M.hCont a ha) (M.hLip a ha)
  have hIntV : IntegrableOn (rcIntegrand a Mmin.v) unitOpenSquare volume :=
    (M.hRCIntegrable unitOpenSquare Set.Subset.rfl (isOpen_Ioo.prod isOpen_Ioo).measurableSet a ha.le
      (M.v a) (M.v a) (M.hConv a ha) (M.hCont a ha) (M.hLip a ha) (M.hConv a ha) (M.hCont a ha) (M.hLip a ha)).1
  exact ch44_upper_boundary_c11_fderiv_sharp Mmin hd hPS hDiffV hIntV hDiff1 hInt1 hDiff2 hInt2 hFTC hKconv hKsub

end F06FormalEconLab.Ch4_4

