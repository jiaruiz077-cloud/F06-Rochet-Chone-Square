import F06FormalEconLab.Ch4_4.LocalC11Defs
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Normed.Lp.ProdLp

namespace F06FormalEconLab.Ch4_4
open MeasureTheory

/-- 1D interval-integral Cauchy-Schwarz inequality adapted from `econlib` to Lean 4.36.0. -/
theorem integral_mul_sq_le_mul_sq
    {g h : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b)
    (hg2 : IntervalIntegrable (fun x => g x ^ 2) volume a b)
    (hh2 : IntervalIntegrable (fun x => h x ^ 2) volume a b)
    (hgh : IntervalIntegrable (fun x => g x * h x) volume a b) :
    (∫ x in a..b, g x * h x) ^ 2 ≤ (∫ x in a..b, g x ^ 2) * (∫ x in a..b, h x ^ 2) := by
  have hpoly (t : ℝ) : 0 ≤
      (∫ x in a..b, g x ^ 2) * (t * t) +
        (2 * (∫ x in a..b, g x * h x)) * t + (∫ x in a..b, h x ^ 2) := by
    have hn := intervalIntegral.integral_nonneg (μ := volume) hab (fun x _ => sq_nonneg (t * g x + h x))
    have he : (fun x => (t * g x + h x) ^ 2) =
        (fun x => (t * t * g x ^ 2 + (2 * t) * (g x * h x)) + h x ^ 2) := by
      funext x
      ring
    rw [he, intervalIntegral.integral_add ((hg2.const_mul _).add (hgh.const_mul _)) hh2,
      intervalIntegral.integral_add (hg2.const_mul _) (hgh.const_mul _),
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul] at hn
    convert hn using 1
    ring
  have hd := discrim_le_zero hpoly
  unfold discrim at hd
  nlinarith

/-- Ch. 4.4 §3.4 Eq. (4.4-B): 1D horizontal-slice FTC + Cauchy-Schwarz lower bound
`h² / (32 r) ≤ ∫_{x₀}^r (g')²` on an `H¹` (`L²`-derivative) slice hitting `x = r` with `g(r) = 0` and `h / 4 ≤ g(x₀)`. -/
theorem horizontal_slice_energy_lower_bound
    {g g' : ℝ → ℝ} {h r x₀ : ℝ}
    (hh : 0 < h) (hr : 0 < r) (hx₀_lo : -r ≤ x₀) (hx₀_hi : x₀ ≤ r)
    (hFTC : g r - g x₀ = ∫ x in x₀..r, g' x)
    (hg'1 : IntervalIntegrable g' volume x₀ r)
    (hg'2 : IntervalIntegrable (fun x => (g' x) ^ 2) volume x₀ r)
    (hStart : h / 4 ≤ g x₀) (hEnd : g r = 0) :
    h ^ 2 / (32 * r) ≤ ∫ x in x₀..r, (g' x) ^ 2 := by
  have hneg : (∫ x in x₀..r, -g' x) = g x₀ := by
    rw [intervalIntegral.integral_neg, ← hFTC, hEnd]
    ring
  have hcs := integral_mul_sq_le_mul_sq (g := fun x => -g' x) (h := fun _ => 1)
    hx₀_hi (by simpa only [neg_sq] using hg'2)
    (by simpa only [one_pow] using (intervalIntegrable_const :
      IntervalIntegrable (fun _ : ℝ => (1 : ℝ)) volume x₀ r))
    (by
      simp only [mul_one]
      change IntervalIntegrable (-g') volume x₀ r
      exact hg'1.neg)
  simp only [mul_one, neg_sq, one_pow, intervalIntegral.integral_const, smul_eq_mul] at hcs
  rw [hneg] at hcs
  have hnn := intervalIntegral.integral_nonneg (μ := volume) hx₀_hi (fun x _ => sq_nonneg (g' x))
  have hsq := pow_le_pow_left₀ (show 0 ≤ h / 4 by positivity) hStart 2
  have hlen := mul_le_mul_of_nonneg_left (show r - x₀ ≤ 2 * r by linarith) hnn
  apply (div_le_iff₀ (show 0 < 32 * r by positivity)).2
  nlinarith only [hsq, hcs, hlen]

/-- Ch. 4.4 §3.4 affine-lift admissibility & localization: for supporting affine `P(x) = W(0) + p⋅x`
at `0 ∈ D` where `B_r(0) ⊆ D`, `W - P ≤ h` on `B_r(0)` attaining maximum `h > 0` at `(r, 0)` with
subgradient `q ∈ ∂_D(W - P)(r, 0)`, necessarily `q.2 = 0` and `h / r ≤ q.1`, `max W (P + ℓ)` preserves
convexity and obstacle `ψ`, `ℓ(0, 0) = h/2 > W(0) - P(0)`, and any lift region `S = {ℓ > W - P}`
satisfies `x₁ ∈ (-r, r)` and `0 < ℓ - (W - P) ≤ h`. -/
theorem affineLift_convex_obstacle_and_support_bounds
    {D : Set (ℝ × ℝ)} {W ψ : ℝ × ℝ → ℝ} {p q : ℝ × ℝ} {h r : ℝ}
    (hh : 0 < h) (hr : 0 < r)
    (hWconv : ConvexOn ℝ D W)
    (hObs : ∀ x ∈ D, ψ x ≤ W x)
    (hSup0 : IsSubgrad2D D W (0, 0) p)
    (hBallSub : ∀ x : ℝ × ℝ, sqNorm2D x < r ^ 2 → x ∈ D)
    (hBallMax : ∀ x ∈ D, sqNorm2D x < r ^ 2 → W x - (W (0, 0) + p.1 * x.1 + p.2 * x.2) ≤ h)
    (hAtt : (r, 0) ∈ D)
    (hMax : W (r, 0) - (W (0, 0) + p.1 * r + p.2 * 0) = h)
    (hSub : IsSubgrad2D D (fun x => W x - (W (0, 0) + p.1 * x.1 + p.2 * x.2)) (r, 0) q) :
    let P := fun x : ℝ × ℝ => W (0, 0) + p.1 * x.1 + p.2 * x.2
    q.2 = 0 ∧
    h / r ≤ q.1 ∧
    ConvexOn ℝ D (fun x => max (W x) (P x + reflLiftL h r x)) ∧
    (∀ x ∈ D, ψ x ≤ max (W x) (P x + reflLiftL h r x)) ∧
    reflLiftL h r (0, 0) = h / 2 ∧
    W (0, 0) - P (0, 0) < reflLiftL h r (0, 0) ∧
    ∀ x ∈ D, W x - P x < reflLiftL h r x →
      x.1 ∈ Set.Ioo (-r) r ∧ 0 < reflLiftL h r x - (W x - P x) ∧
      reflLiftL h r x - (W x - P x) ≤ h := by
  have _ := hAtt
  dsimp only
  have hqr : h / r ≤ q.1 := by
    apply (div_le_iff₀ hr).2
    have hs := hSub.2 (0, 0) hSup0.1
    dsimp only at hs
    rw [hMax] at hs
    nlinarith only [hs]
  have hq : q.2 = 0 := by
    by_contra hne
    let t := min (1 / 2 : ℝ) (|q.2| / (2 * (|q.1| + 1)))
    have ht : 0 < t := lt_min (by norm_num) (div_pos (abs_pos.mpr hne) (by positivity))
    have ht1 : t < 1 := (min_le_left _ _).trans_lt (by norm_num)
    have htq : t * (2 * (|q.1| + 1)) ≤ |q.2| :=
      (le_div_iff₀ (by positivity : 0 < 2 * (|q.1| + 1))).1 (min_le_right _ _)
    have hball (s : ℝ) (hs : s ^ 2 = t ^ 2) :
        sqNorm2D (r * (1 - t ^ 2), r * s) < r ^ 2 := by
      calc
        sqNorm2D (r * (1 - t ^ 2), r * s) =
            r ^ 2 - r ^ 2 * t ^ 2 * (1 - t ^ 2) := by
          change (r * (1 - t ^ 2)) ^ 2 + (r * s) ^ 2 = _
          simp only [mul_pow, hs]
          ring
        _ < r ^ 2 := sub_lt_self _ (by
          have : t ^ 2 < 1 := by nlinarith only [ht1, mul_pos ht (sub_pos.mpr ht1)]
          positivity)
    have hsupp (s : ℝ) (hs : s ^ 2 = t ^ 2) : q.2 * s ≤ q.1 * t ^ 2 := by
      have hb := hball s hs
      have hD := hBallSub _ hb
      have hlow := hSub.2 _ hD
      have hup := hBallMax _ hD hb
      dsimp only at hlow hup
      rw [hMax] at hlow
      apply le_of_mul_le_mul_right _ hr
      nlinarith only [hlow, hup]
    have hpos := hsupp t rfl
    have hneg := hsupp (-t) (neg_sq t)
    have habs : |q.2| ≤ q.1 * t := by
      apply abs_le.mpr
      constructor
      · have hstep : -(q.1 * t) * t ≤ q.2 * t := by nlinarith only [hneg]
        exact le_of_mul_le_mul_right hstep ht
      · apply le_of_mul_le_mul_right _ ht
        nlinarith only [hpos]
    have htabs := mul_le_mul_of_nonneg_right (le_abs_self q.1) ht.le
    nlinarith only [htq, habs, htabs, ht, abs_nonneg q.1,
      mul_nonneg (abs_nonneg q.1) ht.le]
  let P := fun x : ℝ × ℝ => W (0, 0) + p.1 * x.1 + p.2 * x.2
  have hP (x) (hx : x ∈ D) : P x ≤ W x := by
    simpa [P] using hSup0.2 x hx
  have hconv : ConvexOn ℝ D (fun x => P x + reflLiftL h r x) := by
    refine ⟨hWconv.1, ?_⟩
    intro x hx y hy a b ha hb hab
    have hf (c : ℝ) (z : ℝ × ℝ) : (c • z).1 = c * z.1 := rfl
    have hg (c : ℝ) (z : ℝ × ℝ) : (c • z).2 = c * z.2 := rfl
    simp only [P, reflLiftL, Prod.fst_add, Prod.snd_add, hf, hg, smul_eq_mul]
    have he : b = 1 - a := by linarith
    rw [he]
    ring_nf
    exact le_rfl
  have hzero : reflLiftL h r (0, 0) = h / 2 := by
    unfold reflLiftL
    change (h / (2 * r)) * (0 + r) = h / 2
    rw [zero_add]
    field_simp
  refine ⟨hq, hqr, hWconv.sup hconv, fun x hx => (hObs x hx).trans (le_max_left _ _),
    hzero, ?_, ?_⟩
  · rw [hzero]
    simp only [mul_zero, add_zero, sub_self]
    positivity
  · change ∀ x ∈ D, W x - P x < reflLiftL h r x → _
    intro x hx hlt
    have hdiff := sub_nonneg.mpr (hP x hx)
    have hslope : 0 < h / (2 * r) := by positivity
    have hscale : (h / (2 * r)) * (2 * r) = h :=
      div_mul_cancel₀ _ (ne_of_gt (by positivity))
    have hleft : -r < x.1 := by
      have hpos := hdiff.trans_lt hlt
      unfold reflLiftL at hpos
      exact (neg_lt_iff_pos_add).2 (pos_of_mul_pos_right hpos hslope.le)
    have hright : x.1 < r := by
      by_contra! hge
      have hs := hSub.2 x hx
      dsimp only at hs
      rw [hMax, hq, zero_mul, add_zero] at hs
      change h + q.1 * (x.1 - r) ≤ W x - P x at hs
      have hmono := mul_le_mul_of_nonneg_right hqr (sub_nonneg.mpr hge)
      have hhalf : h / (2 * r) ≤ h / r := by
        rw [show h / r = 2 * (h / (2 * r)) by field_simp]
        linarith
      have hmono' := mul_le_mul_of_nonneg_right hhalf (sub_nonneg.mpr hge)
      unfold reflLiftL at hlt
      nlinarith only [hs, hmono, hmono', hlt, hscale]
    refine ⟨⟨hleft, hright⟩, sub_pos.mpr hlt, ?_⟩
    unfold reflLiftL
    have hm := mul_le_mul_of_nonneg_left (show x.1 + r ≤ 2 * r by linarith) hslope.le
    linarith only [hm, hscale, hdiff]

/-- Ch. 4.4 §3.4 algebraic combination of `(4.4-A)` Gauss-Green upper bound and `(4.4-B)` slice
energy lower bound yields `h ≤ 128 * (6 + 4 M / d) * r²` (for `0 ≤ M`). -/
theorem affineLift_quadratic_error_bound
    {h r d M sVol perimE E : ℝ}
    (hh : 0 < h) (hr : 0 < r) (hd : 0 < d) (hM : 0 ≤ M) (hs : 0 < sVol) (hp : 0 ≤ perimE)
    (h44A : E ≤ (3 * h * sVol + M * h * perimE) * 2)
    (hStar : d * perimE ≤ 2 * sVol)
    (h44B : h ^ 2 * sVol / (128 * r ^ 2) ≤ E) :
    h ≤ 128 * (6 + 4 * M / d) * r ^ 2 := by
  have _ := hp
  have hperim := (le_div_iff₀ hd).2 (by linarith : perimE * d ≤ 2 * sVol)
  have hE := h44B.trans h44A
  have hm := mul_le_mul_of_nonneg_left hperim (show 0 ≤ M * h by positivity)
  have hb := (div_le_iff₀ (show 0 < 128 * r ^ 2 by positivity)).1 hE
  have he : h ^ 2 * sVol ≤ (128 * (6 + 4 * M / d) * r ^ 2 * h * sVol) := by
    have ht := mul_le_mul_of_nonneg_right hm (show 0 ≤ 256 * r ^ 2 by positivity)
    simp only [div_eq_mul_inv] at ht ⊢
    nlinarith only [hb, ht]
  apply le_of_mul_le_mul_right _ (show 0 < h * sVol by positivity)
  nlinarith only [he]

/-- Ch. 4.4 §3.5: a convex supporting plane with uniform quadratic upper bound on `B_δ(x) ⊆ D`
implies genuine Fréchet differentiability `HasFDerivAt W (p₁ fst + p₂ snd) x` and subgradient uniqueness. -/
theorem quadraticSupport_implies_hasFDerivAt
    {D : Set (ℝ × ℝ)} {W : ℝ × ℝ → ℝ} {C δ : ℝ} {x p : ℝ × ℝ}
    (hSub : IsSubgrad2D D W x p) (hQuad : HasQuadraticSupportAt D W C δ x p) :
    HasFDerivAt W (p.1 • ContinuousLinearMap.fst ℝ ℝ ℝ + p.2 • ContinuousLinearMap.snd ℝ ℝ ℝ) x ∧
    ∀ p' : ℝ × ℝ, IsSubgrad2D D W x p' → p' = p := by
  let L (q : ℝ × ℝ) :=
    q.1 • ContinuousLinearMap.fst ℝ ℝ ℝ + q.2 • ContinuousLinearMap.snd ℝ ℝ ℝ
  have hL (q z : ℝ × ℝ) : L q z = q.1 * z.1 + q.2 * z.2 := by
    simp [L, smul_eq_mul]
  obtain ⟨hC, hδ, hD, hupper⟩ := hQuad
  have hnorm (y : ℝ × ℝ) :
      sqNorm2D (y.1 - x.1, y.2 - x.2) ≤ 2 * ‖y - x‖ ^ 2 := by
    have h₁ : |y.1 - x.1| ≤ ‖y - x‖ := by
      simpa only [Prod.norm_def, Prod.fst_sub, Prod.snd_sub, Real.norm_eq_abs]
        using le_max_left |y.1 - x.1| |y.2 - x.2|
    have h₂ : |y.2 - x.2| ≤ ‖y - x‖ := by
      simpa only [Prod.norm_def, Prod.fst_sub, Prod.snd_sub, Real.norm_eq_abs]
        using le_max_right |y.1 - x.1| |y.2 - x.2|
    have hb₁ := pow_le_pow_left₀ (abs_nonneg _) h₁ 2
    have hb₂ := pow_le_pow_left₀ (abs_nonneg _) h₂ 2
    rw [sq_abs] at hb₁ hb₂
    exact (add_le_add hb₁ hb₂).trans_eq (by simp [two_mul])
  have hnear (y : ℝ × ℝ) (hy : ‖y - x‖ < δ / 2) :
      sqNorm2D (y.1 - x.1, y.2 - x.2) < δ ^ 2 := by
    have hb := mul_pos (sub_pos.mpr hy) (show 0 < δ / 2 + ‖y - x‖ by positivity)
    nlinarith only [hnorm y, hb, sq_pos_of_pos hδ]
  have hdiff : HasFDerivAt W (L p) x := by
    rw [hasFDerivAt_iff_isLittleO, Asymptotics.isLittleO_iff]
    intro ε hε
    apply Metric.eventually_nhds_iff_ball.mpr
    refine ⟨min (δ / 2) (ε / (2 * C + 1)), lt_min (by positivity) (by positivity), ?_⟩
    intro y hy
    rw [Metric.mem_ball, dist_eq_norm] at hy
    have hball := hnear y (hy.trans_le (min_le_left _ _))
    have hmem := hD y hball
    have hlo := hSub.2 y hmem
    have hup := hupper y hmem hball
    have hsmall := (lt_div_iff₀ (by positivity : 0 < 2 * C + 1)).1
      (hy.trans_le (min_le_right _ _))
    have hbound : 2 * C * ‖y - x‖ ≤ ε := by
      linarith only [hsmall, norm_nonneg (y - x)]
    rw [hL, Prod.fst_sub, Prod.snd_sub, Real.norm_eq_abs, abs_of_nonneg (by linarith)]
    have hm := mul_le_mul_of_nonneg_left (hnorm y) hC
    have he := mul_le_mul_of_nonneg_right hbound (norm_nonneg (y - x))
    nlinarith only [hup, hm, he]
  refine ⟨hdiff, ?_⟩
  intro q hq
  have hmin : IsLocalMin (fun y => W y - L q (y - x)) x := by
    apply Metric.eventually_nhds_iff_ball.mpr
    refine ⟨δ / 2, by positivity, ?_⟩
    intro y hy
    rw [Metric.mem_ball, dist_eq_norm] at hy
    have hs := hq.2 y (hD y (hnear y hy))
    change W x - L q (x - x) ≤ W y - L q (y - x)
    rw [sub_self, map_zero, sub_zero]
    simp only [hL, Prod.fst_sub, Prod.snd_sub]
    linarith
  have hres : HasFDerivAt (fun y => W y - L q (y - x)) (L p - L q) x := by
    change HasFDerivAt (W - (⇑(L q) ∘ fun y => id y - x)) (L p - L q) x
    simpa only [ContinuousLinearMap.comp_id] using
      hdiff.sub ((L q).hasFDerivAt.comp x ((hasFDerivAt_id x).sub_const x))
  have heq := sub_eq_zero.mp (hmin.hasFDerivAt_eq_zero hres)
  apply Prod.ext
  · have he := congrArg (fun T : (ℝ × ℝ) →L[ℝ] ℝ => T (1, 0)) heq
    simpa [hL] using he.symm
  · have he := congrArg (fun T : (ℝ × ℝ) →L[ℝ] ℝ => T (0, 1)) heq
    simpa [hL] using he.symm

/-- Ch. 4.4 §3.5 semiconcavity / Baïllon–Haddad gradient Lipschitz estimate:
local quadratic support of constant `C` at every point of a convex set `K ⊆ D` implies global
`2C`-Lipschitz continuity `euclidNorm2D (p x - p y) ≤ 2 * C * euclidNorm2D (x - y)` on `K`. -/
theorem quadraticSupport_implies_grad_lipschitz
    {D K : Set (ℝ × ℝ)} {W : ℝ × ℝ → ℝ} {p : ℝ × ℝ → ℝ × ℝ} {C δ : ℝ}
    (hKconv : Convex ℝ K)
    (hSup : ∀ z ∈ K, IsSubgrad2D D W z (p z) ∧ HasQuadraticSupportAt D W C δ z (p z)) :
    ∀ x ∈ K, ∀ y ∈ K, euclidNorm2D (p x - p y) ≤ 2 * C * euclidNorm2D (x - y) := by
  have norm_eq (z : ℝ × ℝ) : euclidNorm2D z = ‖WithLp.toLp 2 z‖ := by
    rw [WithLp.prod_norm_eq_of_L2]
    simp [euclidNorm2D, sqNorm2D, Real.norm_eq_abs, sq_abs]
  have norm_sq (z : ℝ × ℝ) : euclidNorm2D z ^ 2 = sqNorm2D z :=
    Real.sq_sqrt (by unfold sqNorm2D; positivity)
  have norm_nn (z : ℝ × ℝ) : 0 ≤ euclidNorm2D z := Real.sqrt_nonneg _
  have norm_zero : euclidNorm2D (0 : ℝ × ℝ) = 0 := by simp [norm_eq]
  have norm_pos {z : ℝ × ℝ} (hz : z ≠ 0) : 0 < euclidNorm2D z := by
    rw [norm_eq, norm_pos_iff]
    simpa using hz
  have euclid_add_le (a b : ℝ × ℝ) :
      euclidNorm2D (a + b) ≤ euclidNorm2D a + euclidNorm2D b := by
    simpa only [norm_eq, WithLp.toLp_add] using norm_add_le (WithLp.toLp 2 a) (WithLp.toLp 2 b)
  have norm_smul (a : ℝ) (z : ℝ × ℝ) :
      euclidNorm2D (a • z) = |a| * euclidNorm2D z := by
    simp only [norm_eq, WithLp.toLp_smul, norm_smul, Real.norm_eq_abs]
  have norm_sub (x y : ℝ × ℝ) : euclidNorm2D (y - x) = euclidNorm2D (x - y) := by
    simpa only [norm_eq, WithLp.toLp_sub] using
      norm_sub_rev (WithLp.toLp 2 y) (WithLp.toLp 2 x)
  have sq_lt (z : ℝ × ℝ) (hz : euclidNorm2D z < δ) : sqNorm2D z < δ ^ 2 := by
    rw [← norm_sq]
    exact pow_lt_pow_left₀ hz (norm_nn z) (by decide)
  have local_bound (x y : ℝ × ℝ) (hx : x ∈ K) (hy : y ∈ K)
      (hnear : euclidNorm2D (x - y) < δ) :
      euclidNorm2D (p x - p y) ≤ 2 * C * euclidNorm2D (x - y) := by
    obtain ⟨hsx, hC, _, _, hqx⟩ := hSup x hx
    obtain ⟨hsy, _, _, hDy, hqy⟩ := hSup y hy
    by_cases hxy : x = y
    · simp [hxy, norm_zero]
    let d := euclidNorm2D (x - y)
    let u := p x - p y
    have hd : 0 < d := norm_pos (sub_ne_zero.mpr hxy)
    by_cases hu : u = 0
    · change euclidNorm2D u ≤ 2 * C * d
      rw [hu, norm_zero]
      positivity
    let w := (d / euclidNorm2D u) • u
    have hnu := norm_pos hu
    have hw : euclidNorm2D w = d := by
      dsimp only [w]
      rw [norm_smul, abs_of_pos (div_pos hd hnu), div_mul_cancel₀ _ hnu.ne']
    have hsqx : sqNorm2D (y - x) < δ ^ 2 := sq_lt _ ((norm_sub x y).trans_lt hnear)
    have hsqy : sqNorm2D (y + w - y) < δ ^ 2 := by
      rw [add_sub_cancel_left]
      exact sq_lt _ (hw.trans_lt hnear)
    have hmem := hDy (y + w) hsqy
    have hlow := hsx.2 (y + w) hmem
    have hb₁ := hqx y hsy.1 hsqx
    have hb₂ := hqy (y + w) hmem hsqy
    have hsq₁ : sqNorm2D (y - x) = d ^ 2 := by rw [← norm_sq, norm_sub]
    have hsq₂ : sqNorm2D (y + w - y) = d ^ 2 := by
      rw [add_sub_cancel_left, ← norm_sq, hw]
    change W y - (W x + (p x).1 * (y.1 - x.1) + (p x).2 * (y.2 - x.2)) ≤
      C * sqNorm2D (y - x) at hb₁
    change W (y + w) - (W y + (p y).1 * ((y + w).1 - y.1) +
      (p y).2 * ((y + w).2 - y.2)) ≤ C * sqNorm2D (y + w - y) at hb₂
    rw [hsq₁] at hb₁
    rw [hsq₂] at hb₂
    simp only [Prod.fst_add, Prod.snd_add, add_sub_cancel_left] at hlow hb₂
    have hdot : u.1 * w.1 + u.2 * w.2 ≤ 2 * C * d ^ 2 := by
      change ((p x).1 - (p y).1) * w.1 + ((p x).2 - (p y).2) * w.2 ≤ _
      nlinarith only [hlow, hb₁, hb₂]
    have hid : u.1 * w.1 + u.2 * w.2 = euclidNorm2D u * d := by
      change u.1 * ((d / euclidNorm2D u) * u.1) +
        u.2 * ((d / euclidNorm2D u) * u.2) = _
      calc
        _ = (d / euclidNorm2D u) * sqNorm2D u := by unfold sqNorm2D; ring
        _ = _ := by rw [← norm_sq]; field_simp
    rw [hid] at hdot
    apply le_of_mul_le_mul_right _ hd
    nlinarith only [hdot]
  intro x hx y hy
  obtain ⟨_, hC, hδ, _, _⟩ := hSup x hx
  let d := euclidNorm2D (x - y)
  obtain ⟨N, hN⟩ := exists_nat_gt (d / δ)
  have hNpos : 0 < (N : ℝ) := (div_nonneg (norm_nn _) hδ.le).trans_lt hN
  have hstep : d / N < δ :=
    (div_lt_iff₀ hNpos).2 (by simpa [mul_comm] using (div_lt_iff₀ hδ).1 hN)
  let z (i : ℕ) := x + ((i : ℝ) / N) • (y - x)
  have hz (i : ℕ) (hi : i ≤ N) : z i ∈ K := by
    have hi' : (i : ℝ) ≤ N := by exact_mod_cast hi
    have ha : (i : ℝ) / N ≤ 1 := (div_le_iff₀ hNpos).2 (by simpa using hi')
    have he : z i = (1 - (i : ℝ) / N) • x + ((i : ℝ) / N) • y := by
      apply Prod.ext
      · change x.1 + ((i : ℝ) / N) * (y.1 - x.1) = _
        change _ = (1 - (i : ℝ) / N) * x.1 + ((i : ℝ) / N) * y.1
        ring
      · change x.2 + ((i : ℝ) / N) * (y.2 - x.2) = _
        change _ = (1 - (i : ℝ) / N) * x.2 + ((i : ℝ) / N) * y.2
        ring
    rw [he]
    exact hKconv hx hy (sub_nonneg.mpr ha) (by positivity) (by ring)
  have hdist (i : ℕ) : euclidNorm2D (z i - z (i + 1)) = d / N := by
    have he : z i - z (i + 1) = (1 / (N : ℝ)) • (x - y) := by
      apply Prod.ext
      · change x.1 + ((i : ℝ) / N) * (y.1 - x.1) -
          (x.1 + (((i + 1 : ℕ) : ℝ) / N) * (y.1 - x.1)) =
          (1 / (N : ℝ)) * (x.1 - y.1)
        push_cast
        ring
      · change x.2 + ((i : ℝ) / N) * (y.2 - x.2) -
          (x.2 + (((i + 1 : ℕ) : ℝ) / N) * (y.2 - x.2)) =
          (1 / (N : ℝ)) * (x.2 - y.2)
        push_cast
        ring
    rw [he, norm_smul, abs_of_nonneg (by positivity)]
    change (1 / (N : ℝ)) * d = d / N
    ring
  have hz0 : z 0 = x := by simp [z]
  have hzN : z N = y := by simp [z, hNpos.ne']
  have hsum (i : ℕ) (hi : i ≤ N) :
      euclidNorm2D (p x - p (z i)) ≤ (i : ℝ) * (2 * C * (d / N)) := by
    induction i with
    | zero => simp [hz0, norm_zero]
    | succ i ih =>
      have hprev : i ≤ N := Nat.le_of_succ_le hi
      have hloc := local_bound (z i) (z (i + 1)) (hz i hprev) (hz (i + 1) hi)
        ((hdist i).trans_lt hstep)
      rw [hdist] at hloc
      calc
        _ = euclidNorm2D ((p x - p (z i)) + (p (z i) - p (z (i + 1)))) := by
          rw [sub_add_sub_cancel]
        _ ≤ _ := (euclid_add_le _ _).trans (by push_cast; linarith only [ih hprev, hloc])
  have hfinal := hsum N le_rfl
  rw [hzN] at hfinal
  change euclidNorm2D (p x - p y) ≤ 2 * C * d
  convert hfinal using 1
  field_simp

/-- Ch. 4.4 §3.6 return to original upper boundaries: even symmetry across `x₁ = 0` / `x₂ = 0`
implies `∂₁W(0, t₂) = 0` and `∂₂W(t₁, 0) = 0`, transferring via `U(t) = v(e - t) + A(t₁ + t₂)` on
`quadrant = [0, 1]²` to inward normal derivatives `HasDerivWithinAt ... A (Set.Icc 0 1) 1` on the
east edge `y₁ = 1` and north edge `y₂ = 1` (without assuming `v` is defined outside `[0, 1]²`). -/
theorem evenReflected_upper_boundary_normal_deriv
    {U v : ℝ × ℝ → ℝ} {A t₁ t₂ : ℝ}
    (hRel : ∀ y ∈ quadrant, U y = v (1 - y.1, 1 - y.2) + A * (y.1 + y.2))
    (hDiff₁ : DifferentiableAt ℝ (evenReflect U) (0, t₂))
    (hDiff₂ : DifferentiableAt ℝ (evenReflect U) (t₁, 0))
    (ht₁ : t₁ ∈ Set.Icc (0 : ℝ) 1) (ht₂ : t₂ ∈ Set.Icc (0 : ℝ) 1) :
    fderiv ℝ (evenReflect U) (0, t₂) (1, 0) = 0 ∧
    fderiv ℝ (evenReflect U) (t₁, 0) (0, 1) = 0 ∧
    HasDerivWithinAt (fun y₁ : ℝ => v (y₁, 1 - t₂)) A (Set.Icc (0 : ℝ) 1) 1 ∧
    HasDerivWithinAt (fun y₂ : ℝ => v (1 - t₁, y₂)) A (Set.Icc (0 : ℝ) 1) 1 := by
  have even_zero {f : ℝ → ℝ} {d : ℝ} (hf : HasDerivAt f d 0)
      (he : ∀ s, f (-s) = f s) : d = 0 := by
    have hn := hf.comp_of_eq 0 (hasDerivAt_id' (0 : ℝ)).neg (by simp)
    have hn' : HasDerivAt f (-d) 0 := by
      simpa only [mul_neg, mul_one, Function.comp_def, Pi.neg_apply, he] using hn
    have heq := hf.unique hn'
    linarith
  have h₁ : HasDerivAt (fun s => evenReflect U (s, t₂))
      (fderiv ℝ (evenReflect U) (0, t₂) (1, 0)) 0 :=
    hDiff₁.hasFDerivAt.comp_hasDerivAt_of_eq 0
      ((hasDerivAt_id' (0 : ℝ)).prodMk (hasDerivAt_const 0 t₂)) rfl
  have h₂ : HasDerivAt (fun s => evenReflect U (t₁, s))
      (fderiv ℝ (evenReflect U) (t₁, 0) (0, 1)) 0 :=
    hDiff₂.hasFDerivAt.comp_hasDerivAt_of_eq 0
      ((hasDerivAt_const 0 t₁).prodMk (hasDerivAt_id' (0 : ℝ))) rfl
  have hz₁ := even_zero h₁ (fun s => evenReflect_neg_fst U (s, t₂))
  have hz₂ := even_zero h₂ (fun s => evenReflect_neg_snd U (t₁, s))
  rw [hz₁] at h₁
  rw [hz₂] at h₂
  have transfer {f w : ℝ → ℝ} {t : ℝ} (hf : HasDerivAt f 0 0)
      (hw : ∀ y ∈ Set.Icc (0 : ℝ) 1, w y = f (1 - y) - A * (1 - y + t)) :
      HasDerivWithinAt w A (Set.Icc (0 : ℝ) 1) 1 := by
    have harg : HasDerivAt (fun y : ℝ => 1 - y) (-1) 1 := by
      simpa using (hasDerivAt_id (1 : ℝ)).const_sub 1
    have hc := hf.comp_of_eq 1 harg (sub_self (1 : ℝ)).symm
    have ha := (harg.add_const t).const_mul A
    have hb : HasDerivAt (fun y => f (1 - y) - A * (1 - y + t)) A 1 := by
      change HasDerivAt ((f ∘ fun y => 1 - y) - fun y => A * (1 - y + t)) A 1
      convert hc.sub ha using 1
      ring
    exact hb.hasDerivWithinAt.congr hw (hw 1 (by simp))
  refine ⟨hz₁, hz₂, transfer (t := t₂) h₁ ?_, transfer (t := t₁) h₂ ?_⟩
  · intro y hy
    have hy' : 1 - y ∈ Set.Icc (0 : ℝ) 1 := ⟨by linarith [hy.2], by linarith [hy.1]⟩
    have he := hRel (1 - y, t₂) ⟨hy', ht₂⟩
    simp only [evenReflect, absReflect, abs_of_nonneg hy'.1, abs_of_nonneg ht₂.1]
    dsimp only at he
    rw [show 1 - (1 - y) = y by ring] at he
    linarith
  · intro y hy
    have hy' : 1 - y ∈ Set.Icc (0 : ℝ) 1 := ⟨by linarith [hy.2], by linarith [hy.1]⟩
    have he := hRel (t₁, 1 - y) ⟨ht₁, hy'⟩
    simp only [evenReflect, absReflect, abs_of_nonneg hy'.1, abs_of_nonneg ht₁.1]
    dsimp only at he
    rw [show 1 - (1 - y) = y by ring] at he
    nlinarith only [he]

end F06FormalEconLab.Ch4_4
