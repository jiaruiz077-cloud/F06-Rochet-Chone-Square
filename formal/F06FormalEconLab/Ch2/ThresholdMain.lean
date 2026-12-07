import F06FormalEconLab.Ch2.ThresholdDefs
import Mathlib.Analysis.Normed.Affine.AddTorsorBases

open Filter
open scoped Topology

namespace F06FormalEconLab.Ch2

/-- Ch. 2 §2.3 localization step: no supporting affine face can cross an exact contact chord line. -/
theorem no_supporting_face_crosses_paid_chord
    {v : ℝ × ℝ → ℝ} {c₀ : ℝ} {p n : ℝ × ℝ} {α : ℝ}
    (hSupp : IsSupportingAffine v c₀ p)
    (hLineZero : ∀ w ∈ affineContactSet v c₀ p, n.1 * w.1 + n.2 * w.2 = α)
    {x y : ℝ × ℝ} (hx : x ∈ unitClosedSquare) (hy : y ∈ unitClosedSquare)
    (hxNeg : n.1 * x.1 + n.2 * x.2 < α) (hyPos : α < n.1 * y.1 + n.2 * y.2)
    (hCross : let t := (α - (n.1 * x.1 + n.2 * x.2)) / ((n.1 * y.1 + n.2 * y.2) - (n.1 * x.1 + n.2 * x.2))
      ((1 - t) • x + t • y) ∈ affineContactSet v c₀ p ∧
      v ((1 - t) • x + t • y) = (1 - t) * v x + t * v y) :
    False := by
  let t := (α - (n.1 * x.1 + n.2 * x.2)) /
    ((n.1 * y.1 + n.2 * y.2) - (n.1 * x.1 + n.2 * x.2))
  have hd : 0 < (n.1 * y.1 + n.2 * y.2) - (n.1 * x.1 + n.2 * x.2) := by linarith
  have ht : 0 < t := div_pos (by linarith) hd
  have ht' : t < 1 := (div_lt_one hd).2 (by linarith)
  change ((1 - t) • x + t • y) ∈ affineContactSet v c₀ p ∧
    v ((1 - t) • x + t • y) = (1 - t) * v x + t * v y at hCross
  have h := hCross.1.2
  rw [hCross.2] at h
  change (1 - t) * v x + t * v y =
    c₀ + p.1 * ((1 - t) * x.1 + t * y.1) + p.2 * ((1 - t) * x.2 + t * y.2) at h
  have hxgap := sub_nonneg.mpr (hSupp x hx)
  have hygap := mul_nonneg ht.le (sub_nonneg.mpr (hSupp y hy))
  have heq : v x = c₀ + p.1 * x.1 + p.2 * x.2 := by
    by_contra hne
    have := mul_pos (sub_pos.mpr ht') (lt_of_le_of_ne hxgap (by intro he; apply hne; linarith))
    nlinarith only [h, hygap, this]
  exact hxNeg.ne (hLineZero x ⟨hx, heq⟩)

/-- Every symmetric paid southwest chord `HasPaidSWChordAt v S` is a genuine paid two-ended chord. -/
theorem paidSWChordAt_implies_paidTwoEndedChord
    {v : ℝ × ℝ → ℝ} {S : ℝ}
    (h : HasPaidSWChordAt v S) :
    HasPaidTwoEndedChord v := by
  rcases h with ⟨⟨hS0, hS1⟩, c, p, hp, hpaid, hsupp, hface⟩
  have leftSq : (0, S) ∈ unitClosedSquare := ⟨⟨le_rfl, zero_le_one⟩, ⟨hS0.le, hS1.le⟩⟩
  have rightSq : (S, 0) ∈ unitClosedSquare := ⟨⟨hS0.le, hS1.le⟩, ⟨le_rfl, zero_le_one⟩⟩
  refine ⟨c, (p, p), fun h => hp.ne' (congrArg Prod.fst h), hsupp, ?_, ?_, ?_, ?_⟩
  · intro y hy
    have he := hy.2
    rw [hface] at hy
    have hs : y.1 + y.2 = S := hy.2
    change v y = c + p * y.1 + p * y.2 at he
    nlinarith only [he, hpaid, congrArg (p * ·) hs]
  · refine ⟨(0, S), (1, -1), fun h => one_ne_zero (congrArg Prod.fst h), ?_⟩
    intro y hy
    rw [hface] at hy
    have hs : y.1 + y.2 = S := hy.2
    refine ⟨y.1, Prod.ext ?_ ?_⟩
    · change y.1 = 0 + y.1 * 1
      ring
    · change y.2 = S + y.1 * (-1)
      linarith
  · have hi : S / 2 ∈ Set.Ioo (0 : ℝ) 1 := ⟨by linarith, by linarith⟩
    refine ⟨(S / 2, S / 2), ?_, ⟨hi, hi⟩⟩
    rw [hface]
    exact ⟨⟨⟨hi.1.le, hi.2.le⟩, ⟨hi.1.le, hi.2.le⟩⟩, by dsimp [coordSum]; ring⟩
  · refine ⟨(0, S), ⟨?_, leftSq, ?_⟩, (S, 0), ⟨?_, rightSq, ?_⟩, ?_⟩
    · rw [hface]; exact ⟨leftSq, zero_add S⟩
    · exact fun h => lt_irrefl (0 : ℝ) h.1.1
    · rw [hface]; exact ⟨rightSq, add_zero S⟩
    · exact fun h => lt_irrefl (0 : ℝ) h.2.1
    · exact fun h => hS0.ne (congrArg Prod.fst h)

/-- Ch. 2 §2.4 cutoff identity: `t_a ∈ (0, √(2/3)]`, `(3/2) t_a^2 + 2 a t_a = 1`, and `κ(t_a) = a`. -/
theorem exclCutoff_spec_and_kappa_inv {a : ℝ} (ha : 0 ≤ a) :
    0 < exclCutoff a ∧
    exclCutoff a ≤ Real.sqrt (2 / 3) ∧
    (3 / 2) * (exclCutoff a) ^ 2 + 2 * a * exclCutoff a = 1 ∧
    kappa (exclCutoff a) = a := by
  have hr := Real.sq_sqrt (show 0 ≤ 4 * a ^ 2 + 6 by positivity)
  have hpos : 0 < exclCutoff a := by
    unfold exclCutoff
    have hs := Real.sqrt_nonneg (4 * a ^ 2 + 6)
    by_contra! h
    nlinarith only [hr, hs, ha, mul_nonneg (show 0 ≤ 2 * a - Real.sqrt (4 * a ^ 2 + 6) by linarith)
      (show 0 ≤ 2 * a + Real.sqrt (4 * a ^ 2 + 6) by positivity)]
  have he : (3 / 2) * exclCutoff a ^ 2 + 2 * a * exclCutoff a = 1 := by
    unfold exclCutoff
    nlinarith only [hr]
  refine ⟨hpos, ?_, he, ?_⟩
  · apply Real.le_sqrt_of_sq_le
    nlinarith only [he, mul_nonneg ha hpos.le]
  · unfold kappa
    field_simp [hpos.ne']
    nlinarith only [he]

/-- Ch. 2 §2.4 Eq. (5)–(6): `innerProfile b` is globally `C^1`, convex, nonnegative,
strictly increasing/positive above `exclCutoff b`, and satisfies `3 - 2 h_b'' = -2(b - h_b')/s`. -/
theorem innerProfile_hasDerivAt_and_convex {b : ℝ} (hb : 0 ≤ b) :
    (∀ s : ℝ, HasDerivAt (innerProfile b) (innerProfileDeriv b s) s) ∧
    ConvexOn ℝ Set.univ (innerProfile b) ∧
    (∀ s : ℝ, 0 ≤ innerProfile b s) ∧
    (∀ s : ℝ, exclCutoff b < s → 0 < innerProfileDeriv b s ∧ 0 < innerProfile b s) ∧
    (∀ s : ℝ, exclCutoff b < s →
      3 - 2 * ((3 / 4 : ℝ) + 1 / (2 * s ^ 2)) = -(2 * (b - innerProfileDeriv b s) / s)) := by
  let t := exclCutoff b
  obtain ⟨ht, _, _, hkt⟩ := exclCutoff_spec_and_kappa_inv hb
  have ht0 : 0 < t := ht
  have hzero : b + (3 / 4) * t - 1 / (2 * t) = 0 := by
    unfold kappa at hkt
    change b + (3 / 4) * exclCutoff b - 1 / (2 * exclCutoff b) = 0
    linarith
  let g := fun s : ℝ => b * (s - t) + (3 / 8) * (s ^ 2 - t ^ 2) -
    (1 / 2) * (Real.log s - Real.log t)
  have hg : ∀ s > 0, HasDerivAt g (b + (3 / 4) * s - 1 / (2 * s)) s := by
    intro s hs
    have hi := hasDerivAt_id s
    have h := (((hi.sub_const t).const_mul b).add
      (((hi.pow 2).sub_const (t ^ 2)).const_mul (3 / 8 : ℝ))).sub
      (((Real.hasDerivAt_log hs.ne').sub_const (Real.log t)).const_mul (1 / 2 : ℝ))
    convert h using 1
    · rfl
    · simp only [id_eq, Nat.cast_ofNat, show 2 - 1 = (1 : ℕ) by decide, pow_one, mul_one]
      field_simp [hs.ne']
      ring
  have hleft : ∀ s ≤ t, innerProfile b s = 0 := fun s hs => ite_eq_left hs
  have hright : ∀ s ≥ t, innerProfile b s = g s := by
    intro s hs
    rcases hs.eq_or_lt with rfl | hs
    · simp [g, hleft t le_rfl]
    · rw [innerProfile, ite_eq_right hs.not_ge, Real.log_div (ht0.trans hs).ne' ht0.ne']
  have hd : ∀ s, HasDerivAt (innerProfile b) (innerProfileDeriv b s) s := by
    intro s
    rcases lt_trichotomy s t with hs | rfl | hs
    · rw [innerProfileDeriv, ite_eq_left hs.le]
      apply (hasDerivAt_const s (0 : ℝ)).congr_of_eventuallyEq
      filter_upwards [Iio_mem_nhds hs] with u hu
      exact hleft u (le_of_lt hu)
    · rw [innerProfileDeriv, ite_eq_left (show t ≤ exclCutoff b from le_rfl)]
      have hl : HasDerivWithinAt (innerProfile b) 0 (Set.Iic t) t :=
        (hasDerivAt_const t (0 : ℝ)).hasDerivWithinAt.congr hleft (hleft t le_rfl)
      have hr : HasDerivWithinAt (innerProfile b) 0 (Set.Ici t) t :=
        (hzero ▸ hg t ht0).hasDerivWithinAt.congr hright (hright t le_rfl)
      have hu := hl.hasFDerivWithinAt.union hr.hasFDerivWithinAt
      rw [Set.Iic_union_Ici, hasFDerivWithinAt_univ] at hu
      simpa using hu.hasDerivAt
    · rw [innerProfileDeriv, ite_eq_right hs.not_ge]
      apply (hg s (ht0.trans hs)).congr_of_eventuallyEq
      filter_upwards [Ioi_mem_nhds hs] with u hu
      exact hright u (le_of_lt hu)
  have hinc : ∀ {x y : ℝ}, 0 < x → x < y →
      b + (3 / 4) * x - 1 / (2 * x) < b + (3 / 4) * y - 1 / (2 * y) := by
    intro x y hx hxy
    have hh := one_div_lt_one_div_of_lt (show 0 < 2 * x by positivity)
      (show 2 * x < 2 * y by linarith)
    linarith
  have hpos : ∀ s > t, 0 < innerProfileDeriv b s := by
    intro s hs
    rw [innerProfileDeriv, ite_eq_right hs.not_ge, ← hzero]
    exact hinc ht0 hs
  have hmono : Monotone (innerProfileDeriv b) := by
    intro x y hxy
    by_cases hx : x ≤ t
    · rw [innerProfileDeriv, ite_eq_left hx]
      by_cases hy : y ≤ t
      · rw [innerProfileDeriv, ite_eq_left hy]
      · exact (hpos y (lt_of_not_ge hy)).le
    · rcases hxy.eq_or_lt with rfl | hxy
      · exact le_rfl
      · have hx' : t < x := lt_of_not_ge hx
        rw [innerProfileDeriv, ite_eq_right hx, innerProfileDeriv, ite_eq_right (hx'.trans hxy).not_ge]
        exact (hinc (ht0.trans hx') hxy).le
  have hcont : Continuous (innerProfile b) := continuous_iff_continuousAt.mpr fun s => (hd s).continuousAt
  have hstrict : StrictMonoOn (innerProfile b) (Set.Ici t) := by
    apply strictMonoOn_of_deriv_pos (convex_Ici t) hcont.continuousOn
    intro s hs
    rw [(hd s).deriv, interior_Ici] at *
    exact hpos s hs
  have hp : ∀ s > t, 0 < innerProfile b s := by
    intro s hs
    simpa only [hleft t le_rfl] using hstrict (Set.self_mem_Ici) hs.le hs
  refine ⟨hd, ?_, ?_, fun s hs => ⟨hpos s hs, hp s hs⟩, ?_⟩
  · apply Monotone.convexOn_univ_of_deriv (fun s => (hd s).differentiableAt)
    convert hmono using 1
    funext s
    exact (hd s).deriv
  · intro s
    by_cases hs : s ≤ t
    · rw [hleft s hs]
    · exact (hp s (lt_of_not_ge hs)).le
  · intro s hs
    rw [innerProfileDeriv, ite_eq_right hs.not_ge]
    field_simp [(ht0.trans hs).ne']
    ring

private theorem kappa_strictAnti : StrictAntiOn kappa (Set.Ioi 0) := by
  intro x hx y _ hxy
  have hx0 : 0 < x := hx
  have h := one_div_lt_one_div_of_lt (show 0 < 2 * x by positivity)
    (show 2 * x < 2 * y by linarith)
  unfold kappa
  linarith

private theorem cutoff_lt_of_kappa_lt {a S : ℝ} (ha : 0 ≤ a) (hS : 0 < S)
    (h : kappa S < a) : exclCutoff a < S := by
  obtain ⟨ht, _, _, he⟩ := exclCutoff_spec_and_kappa_inv ha
  by_contra! hs
  exact h.not_ge (he ▸ kappa_strictAnti.antitoneOn hS ht hs)

private theorem innerProfile_strict_tangent {b S s : ℝ} (hb : 0 ≤ b)
    (ht : exclCutoff b < S) (hs : s < S) :
    innerProfile b S + innerProfileDeriv b S * (s - S) < innerProfile b s := by
  obtain ⟨hd, _, _, hp, _⟩ := innerProfile_hasDerivAt_and_convex hb
  have hc : Continuous (innerProfile b) := continuous_iff_continuousAt.mpr
    fun w => (hd w).continuousAt
  obtain ⟨c, hc', he⟩ := exists_deriv_eq_slope (innerProfile b) hs hc.continuousOn
    (fun w _ => (hd w).differentiableAt.differentiableWithinAt)
  rw [(hd c).deriv] at he
  have hlt : innerProfileDeriv b c < innerProfileDeriv b S := by
    by_cases h : c ≤ exclCutoff b
    · rw [innerProfileDeriv, ite_eq_left h]
      exact (hp S ht).1
    · have hanti := kappa_strictAnti (show 0 < c from
        (exclCutoff_spec_and_kappa_inv hb).1.trans (lt_of_not_ge h))
        ((exclCutoff_spec_and_kappa_inv hb).1.trans ht) hc'.2
      unfold kappa at hanti
      rw [innerProfileDeriv, ite_eq_right h, innerProfileDeriv, ite_eq_right ht.not_ge]
      linarith
  rw [he] at hlt
  have := (div_lt_iff₀ (sub_pos.mpr hs)).1 hlt
  linarith

private theorem coordSum_mix (x y : ℝ × ℝ) (u w : ℝ) :
    coordSum (u • x + w • y) = u * coordSum x + w * coordSum y := by
  change u * x.1 + w * y.1 + (u * x.2 + w * y.2) =
    u * (x.1 + x.2) + w * (y.1 + y.2)
  ring

private theorem mix_left (x y : ℝ × ℝ) {t w : ℝ} (ht : t ≠ 0) :
    (1 - w / t) • x + (w / t) • ((1 - t) • x + t • y) =
      (1 - w) • x + w • y := by
  rw [smul_add, smul_smul, smul_smul, ← add_assoc, ← add_smul]
  rw [div_mul_cancel₀ _ ht]
  congr 2
  field_simp
  ring

private theorem convex_across_coordSum {Q : Set (ℝ × ℝ)} {S : ℝ} {G : ℝ × ℝ → ℝ}
    (hQ : Convex ℝ Q) (hn : ∀ y ∈ Q, 0 ≤ G y)
    (hz : ∀ y, coordSum y = S → G y = 0)
    (hside : ∀ {x y}, x ∈ Q → y ∈ Q → ∀ {u w : ℝ},
      0 ≤ u → 0 ≤ w → u + w = 1 →
      (coordSum x ≤ S ∧ coordSum y ≤ S ∨ S ≤ coordSum x ∧ S ≤ coordSum y) →
      G (u • x + w • y) ≤ u * G x + w * G y)
    {x y : ℝ × ℝ} (hx : x ∈ Q) (hy : y ∈ Q) {u w : ℝ}
    (hu : 0 ≤ u) (hw : 0 ≤ w) (huw : u + w = 1) :
    G (u • x + w • y) ≤ u * G x + w * G y := by
  by_cases hsame : coordSum x ≤ S ∧ coordSum y ≤ S ∨ S ≤ coordSum x ∧ S ≤ coordSum y
  · exact hside hx hy hu hw huw hsame
  have hcross : ∀ {x y} (hx : x ∈ Q) (hy : y ∈ Q) {u w : ℝ}
      (hu : 0 ≤ u) (hw : 0 ≤ w) (huw : u + w = 1),
      coordSum x < S → S < coordSum y →
      G (u • x + w • y) ≤ u * G x + w * G y := by
    intro x y hx hy u w hu hw huw hxs hys
    let t := (S - coordSum x) / (coordSum y - coordSum x)
    have hd : 0 < coordSum y - coordSum x := by linarith
    have ht : 0 < t := div_pos (by linarith) hd
    have ht1 : t < 1 := (div_lt_one hd).2 (by linarith)
    let c := (1 - t) • x + t • y
    have hc : c ∈ Q := hQ hx hy (by linarith) ht.le (by ring)
    have hs : coordSum c = S := by
      dsimp [c]
      rw [coordSum_mix]
      dsimp [t]
      field_simp
      ring
    have hcut := hz c hs
    by_cases hwt : w ≤ t
    · have hratio : w / t ≤ 1 := (div_le_one ht).2 hwt
      have hbound := hside hx hc (sub_nonneg.mpr hratio) (div_nonneg hw ht.le)
        (show 1 - w / t + w / t = 1 by ring) (Or.inl ⟨hxs.le, hs.le⟩)
      change G ((1 - w / t) • x + (w / t) • ((1 - t) • x + t • y)) ≤ _ at hbound
      rw [mix_left x y ht.ne', hcut, mul_zero, add_zero, show 1 - w = u by linarith] at hbound
      have hh : 1 - w / t ≤ u := by
        have := (le_div_iff₀ ht).2 (show w * t ≤ w from by nlinarith only [mul_nonneg hw (sub_nonneg.mpr ht1.le)])
        linarith
      exact hbound.trans ((mul_le_mul_of_nonneg_right hh (hn x hx)).trans
        (le_add_of_nonneg_right (mul_nonneg hw (hn y hy))))
    · have hden : 0 < 1 - t := sub_pos.mpr ht1
      have hratio : u / (1 - t) ≤ 1 := (div_le_one hden).2 (by linarith)
      have hbound := hside hy hc (sub_nonneg.mpr hratio) (div_nonneg hu hden.le)
        (show 1 - u / (1 - t) + u / (1 - t) = 1 by ring) (Or.inr ⟨hys.le, hs.ge⟩)
      have hc' : c = (1 - (1 - t)) • y + (1 - t) • x := by
        dsimp [c]
        rw [sub_sub_cancel, add_comm]
      rw [hc', mix_left y x hden.ne', ← hc', hcut, mul_zero, add_zero,
        show 1 - u = w by linarith, add_comm (w • y)] at hbound
      have hh : 1 - u / (1 - t) ≤ w := by
        have := (le_div_iff₀ hden).2 (show u * (1 - t) ≤ u from by nlinarith only [mul_nonneg hu ht.le])
        linarith
      exact hbound.trans ((mul_le_mul_of_nonneg_right hh (hn y hy)).trans
        (le_add_of_nonneg_left (mul_nonneg hu (hn x hx))))
  push Not at hsame
  rcases lt_trichotomy (coordSum x) S with hxs | hxs | hxs
  · exact hcross hx hy hu hw huw hxs (hsame.1 hxs.le)
  · exact False.elim ((hsame.2 hxs.ge).not_ge (hsame.1 hxs.le).le)
  · simpa only [add_comm] using hcross hy hx hw hu (by linarith) (hsame.2 hxs.le) hxs

/-- Ch. 2 §2.5 Eq. (7): gluing `innerProfile b` across `coordSum = S` yields a nonnegative convex function
which retains the paid SW chord at `b > κ(S)` and has exact zero set `swTriangle S` at `b = κ(S)`. -/
theorem continuationProfile_convex_nonneg_and_zeroSet
    {a b S : ℝ} {v_a : ℝ × ℝ → ℝ}
    (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hS0 : 0 < S) (hS1 : S < 1) (hSub : S ≤ Real.sqrt (2 / 3))
    (hTa : exclCutoff a < S) (hTb : exclCutoff b ≤ S)
    (hConvA : ConvexOn ℝ unitClosedSquare v_a)
    (hInnerA : ∀ y ∈ swTriangle S, v_a y = innerProfile a (coordSum y))
    (hStrictExt : ∀ y ∈ unitClosedSquare, S < coordSum y →
      innerProfile a S + innerProfileDeriv a S * (coordSum y - S) < v_a y) :
    ConvexOn ℝ unitClosedSquare (continuationProfile a b S v_a) ∧
    (∀ y ∈ unitClosedSquare, 0 ≤ continuationProfile a b S v_a y) ∧
    (kappa S < b → HasPaidSWChordAt (continuationProfile a b S v_a) S) ∧
    (b = kappa S → {y ∈ unitClosedSquare | continuationProfile a b S v_a y = 0} = swTriangle S) := by
  obtain ⟨hdb, hcb, hnb, hpb, _⟩ := innerProfile_hasDerivAt_and_convex hb
  have hderiv : ∀ {d}, 0 ≤ d → exclCutoff d ≤ S → innerProfileDeriv d S = d - kappa S := by
    intro d hd hcut
    rcases hcut.eq_or_lt with he | he
    · rw [innerProfileDeriv, ite_eq_left he.ge, ← he, (exclCutoff_spec_and_kappa_inv hd).2.2.2, sub_self]
    · rw [innerProfileDeriv, ite_eq_right he.not_ge, kappa]
      ring
  -- The gluing argument works for any chord sum satisfying the cutoff bounds.
  have _ := hSub
  have hmatch := hderiv ha hTa.le
  have hmatch' := hderiv hb hTb
  let p := innerProfileDeriv b S
  let L := fun y => innerProfile b S + p * (coordSum y - S)
  let V := continuationProfile a b S v_a
  let G := fun y => V y - L y
  have hleft : ∀ y, coordSum y ≤ S → V y = innerProfile b (coordSum y) :=
    fun y hy => ite_eq_left hy
  have hright : ∀ y ∈ unitClosedSquare, S ≤ coordSum y →
      V y = v_a y + (b - a) * (coordSum y - S) + innerProfile b S - innerProfile a S := by
    intro y hy hs
    rcases hs.eq_or_lt with he | he
    · rw [hleft y he.ge, hInnerA y ⟨hy, he.ge⟩, ← he]
      ring
    · exact ite_eq_right he.not_ge
  have hstrict : ∀ y ∈ unitClosedSquare, S < coordSum y → L y < V y := by
    intro y hy hs
    rw [hright y hy hs.le]
    dsimp [L, p]
    nlinarith only [hStrictExt y hy hs, congrArg (· * (coordSum y - S)) (show
      innerProfileDeriv b S = innerProfileDeriv a S + (b - a) by linarith)]
  have htangent : ∀ s : ℝ, innerProfile b S + p * (s - S) ≤ innerProfile b s := by
    intro s
    rcases lt_trichotomy s S with hs | rfl | hs
    · have h := hcb.slope_le_of_hasDerivAt (Set.mem_univ s) (Set.mem_univ S) hs (hdb S)
      rw [slope_def_field] at h
      have hh := (div_le_iff₀ (sub_pos.mpr hs)).1 h
      dsimp [p]
      linarith only [hh]
    · simp
    · have h := hcb.le_slope_of_hasDerivAt (Set.mem_univ S) (Set.mem_univ s) hs (hdb S)
      rw [slope_def_field] at h
      have hh := (le_div_iff₀ (sub_pos.mpr hs)).1 h
      dsimp [p]
      linarith only [hh]
  have hG : ∀ y ∈ unitClosedSquare, 0 ≤ G y := by
    intro y hy
    apply sub_nonneg.mpr
    by_cases hs : coordSum y ≤ S
    · rw [hleft y hs]
      exact htangent _
    · exact (hstrict y hy (lt_of_not_ge hs)).le
  have hseam : ∀ y, coordSum y = S → G y = 0 := by
    intro y hy
    simp [G, L, hleft y hy.le, hy]
  have hLin : ∀ (x y : ℝ × ℝ) (u w : ℝ), u + w = 1 →
      L (u • x + w • y) = u * L x + w * L y := by
    intro x y u w huw
    dsimp [L]
    rw [coordSum_mix]
    rw [show w = 1 - u by linarith]
    ring
  have hside : ∀ {x y : ℝ × ℝ} (hx : x ∈ unitClosedSquare) (hy : y ∈ unitClosedSquare)
      {u w : ℝ} (hu : 0 ≤ u) (hw : 0 ≤ w) (huw : u + w = 1),
      (coordSum x ≤ S ∧ coordSum y ≤ S ∨ S ≤ coordSum x ∧ S ≤ coordSum y) →
      G (u • x + w • y) ≤ u * G x + w * G y := by
    intro x y hx hy u w hu hw huw hside
    dsimp [G]
    rw [hLin x y u w huw]
    rcases hside with ⟨hx', hy'⟩ | ⟨hx', hy'⟩
    · have hz : coordSum (u • x + w • y) ≤ S := by
        rw [coordSum_mix]
        simpa only [← add_mul, huw, one_mul] using
          add_le_add (mul_le_mul_of_nonneg_left hx' hu) (mul_le_mul_of_nonneg_left hy' hw)
      rw [hleft _ hz, hleft _ hx', hleft _ hy', coordSum_mix]
      have h := hcb.2 (Set.mem_univ (coordSum x)) (Set.mem_univ (coordSum y)) hu hw huw
      simp only [smul_eq_mul] at h
      linarith only [h]
    · have hz : S ≤ coordSum (u • x + w • y) := by
        rw [coordSum_mix]
        simpa only [← add_mul, huw, one_mul] using
          add_le_add (mul_le_mul_of_nonneg_left hx' hu) (mul_le_mul_of_nonneg_left hy' hw)
      rw [hright _ (hConvA.1 hx hy hu hw huw) hz, hright _ hx hx', hright _ hy hy', coordSum_mix]
      have h := hConvA.2 hx hy hu hw huw
      simp only [smul_eq_mul] at h
      rw [show w = 1 - u by linarith] at h ⊢
      linarith only [h, show
        (b - a) * (u * coordSum x + (1 - u) * coordSum y - S) =
          u * ((b - a) * (coordSum x - S)) + (1 - u) * ((b - a) * (coordSum y - S)) by ring]
  have hconv : ConvexOn ℝ unitClosedSquare V := by
    refine ⟨hConvA.1, ?_⟩
    intro x hx y hy u w hu hw huw
    have hh := convex_across_coordSum hConvA.1 hG hseam @hside hx hy hu hw huw
    dsimp [G] at hh
    rw [hLin x y u w huw] at hh
    simp only [smul_eq_mul]
    linarith only [hh]
  refine ⟨hconv, ?_, ?_, ?_⟩
  · intro y hy
    change 0 ≤ V y
    by_cases hs : coordSum y ≤ S
    · rw [hleft y hs]; exact hnb _
    · have hh := hstrict y hy (lt_of_not_ge hs)
      have hp : 0 ≤ p := by
        rcases hTb.eq_or_lt with he | he
        · exact (show p = 0 from ite_eq_left he.ge).symm.le
        · exact (hpb S he).1.le
      exact (add_nonneg (hnb S) (mul_nonneg hp (sub_nonneg.mpr (le_of_not_ge hs)))).trans hh.le
  · intro hpaid
    have ht : exclCutoff b < S := by
      refine lt_of_le_of_ne hTb ?_
      intro he
      exact hpaid.ne ((congrArg kappa he).symm.trans (exclCutoff_spec_and_kappa_inv hb).2.2.2)
    refine ⟨⟨hS0, hS1⟩, innerProfile b S - p * S, p, (hpb S ht).1, ?_, ?_, ?_⟩
    · simpa using (hpb S ht).2
    · intro y hy
      have hh := sub_nonneg.mp (hG y hy)
      convert hh using 1
      dsimp [L, coordSum]
      ring
    · ext y
      change (y ∈ unitClosedSquare ∧ V y = _ ) ↔ (y ∈ unitClosedSquare ∧ coordSum y = S)
      have he : innerProfile b S - p * S + p * y.1 + p * y.2 = L y := by
        dsimp [L, coordSum]; ring
      rw [he]
      refine ⟨fun ⟨hy, he⟩ => ⟨hy, ?_⟩, fun ⟨hy, hs⟩ => ⟨hy, ?_⟩⟩
      · rcases lt_trichotomy (coordSum y) S with hs | hs | hs
        · exfalso
          have hgap : L y < innerProfile b (coordSum y) :=
            innerProfile_strict_tangent hb ht hs
          rw [hleft _ hs.le] at he
          exact hgap.ne he.symm
        · exact hs
        · exact False.elim ((hstrict y hy hs).ne he.symm)
      · simp [L, hs, hleft y hs.le]
  · intro he
    have ht : exclCutoff b = S := by
      apply kappa_strictAnti.injOn (exclCutoff_spec_and_kappa_inv hb).1 hS0
      exact (exclCutoff_spec_and_kappa_inv hb).2.2.2.trans he
    have hzero : innerProfile b S = 0 := ite_eq_left ht.ge
    have hp : p = 0 := ite_eq_left ht.ge
    ext y
    change (y ∈ unitClosedSquare ∧ V y = 0) ↔ (y ∈ unitClosedSquare ∧ coordSum y ≤ S)
    refine ⟨fun ⟨hy, hv⟩ => ⟨hy, ?_⟩, fun ⟨hy, hs⟩ => ⟨hy, ?_⟩⟩
    · by_contra! hs
      have hh := hstrict y hy hs
      simp [L, hzero, hp, hv] at hh
    · rw [hleft y hs, innerProfile, ite_eq_left (ht ▸ hs)]

/-- Ch. 2 §2.6 Eq. (8): small-parameter barrier function `B(a)` is strictly decreasing on `[0, 0.04]`,
changes sign between `0.02949` and `0.02951`, and stays strictly positive on `[0, 0.02949]`. -/
theorem lowerBarrierB_pos_on_Icc :
    0 < lowerBarrierB 0 ∧
    StrictAntiOn lowerBarrierB (Set.Icc (0 : ℝ) (4 / 100)) ∧
    0 < lowerBarrierB (2949 / 100000) ∧
    lowerBarrierB (2951 / 100000) < 0 ∧
    ∀ a ∈ Set.Icc (0 : ℝ) (2949 / 100000), 0 < lowerBarrierB a := by
  let f := fun a : ℝ => Real.sqrt (4 * a ^ 2 + 6)
  have hf2 : ∀ a, (f a) ^ 2 = 4 * a ^ 2 + 6 := fun a => Real.sq_sqrt (by positivity)
  have hf : ∀ a, 2 ≤ f a := by
    intro a
    exact Real.le_sqrt_of_sq_le (by nlinarith [sq_nonneg a])
  have hdiff : ∀ a, exclCutoff a - (2 - a) / 3 = (f a - a - 2) / 3 := by
    intro a
    unfold exclCutoff f
    ring
  have hanti : StrictAntiOn lowerBarrierB (Set.Icc (0 : ℝ) (4 / 100)) := by
    intro x hx y hy hxy
    have hsum : 0 ≤ x + y := add_nonneg hx.1 hy.1
    have hsum' : x + y < 1 := by linarith [hx.2, hy.2]
    have hmono : f x ≤ f y := by
      apply Real.sqrt_le_sqrt
      nlinarith only [mul_nonneg (sub_nonneg.mpr hxy.le) hsum]
    have hstep : f y - f x ≤ y - x := by
      by_contra! h
      have h1 := mul_pos (sub_pos.mpr h) (show 0 < f y + f x by linarith [hf x, hf y])
      have h2 := mul_pos (sub_pos.mpr hxy) (show 0 < f y + f x - 4 * (x + y) by
        linarith [hf x, hf y])
      nlinarith only [h1, h2, hf2 x, hf2 y]
    have hmax : max ((f y - y - 2) / 3) 0 ≤ max ((f x - x - 2) / 3) 0 :=
      max_le_max (by linarith) le_rfl
    have hpow := pow_le_pow_left₀ (le_max_right ((f y - y - 2) / 3) 0) hmax 2
    unfold lowerBarrierB
    rw [hdiff, hdiff]
    linarith
  have hlo : (2450199 / 1000000 : ℝ) < f (2949 / 100000) :=
    (Real.lt_sqrt (by norm_num)).2 (by norm_num)
  have hup : f (2951 / 100000) < (2450201 / 1000000 : ℝ) :=
    (Real.sqrt_lt (by norm_num) (by norm_num)).2 (by norm_num)
  have hp : 0 < lowerBarrierB (2949 / 100000) := by
    unfold lowerBarrierB
    rw [hdiff, max_eq_left (by linarith)]
    have hh := mul_pos (show 0 < f (2949 / 100000) - 2450199 / 1000000 by linarith)
      (show 0 < f (2949 / 100000) + 2450199 / 1000000 - 2 * (2 + 2949 / 100000) by linarith)
    nlinarith only [hh]
  have hn : lowerBarrierB (2951 / 100000) < 0 := by
    have hh : max ((f (2951 / 100000) - 2951 / 100000 - 2) / 3) 0 ≤
        (2450201 / 1000000 - 2951 / 100000 - 2) / 3 := max_le (by linarith) (by norm_num)
    have hsq := pow_le_pow_left₀ (le_max_right ((f (2951 / 100000) - 2951 / 100000 - 2) / 3) 0) hh 2
    unfold lowerBarrierB
    rw [hdiff]
    linarith
  have hall : ∀ a ∈ Set.Icc (0 : ℝ) (2949 / 100000), 0 < lowerBarrierB a := by
    intro a ha
    exact hp.trans_le (hanti.antitoneOn ⟨ha.1, ha.2.trans (by norm_num)⟩
      (by norm_num : (2949 / 100000 : ℝ) ∈ Set.Icc 0 (4 / 100)) ha.2)
  exact ⟨hall 0 (by norm_num), hanti, hp, hn, hall⟩

private theorem paidSWChordAt_congr {v w : ℝ × ℝ → ℝ} {S : ℝ}
    (he : ∀ y ∈ unitClosedSquare, v y = w y) (h : HasPaidSWChordAt w S) :
    HasPaidSWChordAt v S := by
  rcases h with ⟨hs, c, p, hp, hpaid, hsupp, hface⟩
  refine ⟨hs, c, p, hp, hpaid, fun y hy => he y hy ▸ hsupp y hy, ?_⟩
  rw [← hface]
  ext y
  change (y ∈ unitClosedSquare ∧ v y = _) ↔ (y ∈ unitClosedSquare ∧ w y = _)
  exact and_congr_right fun hy => by rw [he y hy]

private theorem continue_at_chord (M : Ch2VariationalModel) {a b S : ℝ}
    (ha : 0 < a) (hb : 0 ≤ b) (hc : HasPaidSWChordAt (M.v a) S) (hk : kappa S ≤ b) :
    (kappa S < b → HasPaidSWChordAt (M.v b) S) ∧
    (b = kappa S → {y ∈ unitClosedSquare | M.v b y = 0} = swTriangle S) := by
  obtain ⟨hSub, hka⟩ := M.hSWChordSlope a S ha hc
  have hS := hc.1
  obtain ⟨hInner, hExt⟩ := M.hInnerEq a S ha hc hSub
  have hcut : exclCutoff b ≤ S := by
    obtain ⟨ht, _, _, he⟩ := exclCutoff_spec_and_kappa_inv hb
    by_contra! hs
    exact hk.not_gt (he ▸ kappa_strictAnti hS.1 ht hs)
  obtain ⟨_, _, hpaid, hzero⟩ := continuationProfile_convex_nonneg_and_zeroSet ha.le hb
    hS.1 hS.2 hSub (cutoff_lt_of_kappa_lt ha.le hS.1 hka) hcut (M.hConv a ha) hInner hExt
  have he := M.hContinue a b S ha hc hSub hk
  refine ⟨fun h => paidSWChordAt_congr he (hpaid h), fun h => ?_⟩
  rw [← hzero h]
  ext y
  change (y ∈ unitClosedSquare ∧ M.v b y = 0) ↔
    (y ∈ unitClosedSquare ∧ continuationProfile a b S (M.v a) y = 0)
  exact and_congr_right fun hy => by rw [he y hy]

private theorem kappa_nonneg_of_le_bound {S : ℝ} (hS : 0 < S)
    (hSub : S ≤ Real.sqrt (2 / 3)) : 0 ≤ kappa S := by
  obtain ⟨ht, _, he, hk⟩ := exclCutoff_spec_and_kappa_inv (a := 0) le_rfl
  have hsq : exclCutoff 0 ^ 2 = 2 / 3 := by linarith
  have heq : exclCutoff 0 = Real.sqrt (2 / 3) := by
    rw [← hsq, Real.sqrt_sq ht.le]
  exact hk ▸ kappa_strictAnti.antitoneOn hS ht (heq ▸ hSub)

private theorem chordSums_bounds (M : Ch2VariationalModel) :
    (paidSWChordSums M.v).Nonempty ∧ ∀ S ∈ paidSWChordSums M.v,
      0 < S ∧ S ≤ Real.sqrt (2 / 3) := by
  obtain ⟨S, hS⟩ := M.hClassify 2 (by norm_num) (M.hLargeParam 2 le_rfl)
  refine ⟨⟨S, 2, by norm_num, hS⟩, ?_⟩
  rintro T ⟨a, ha, hT⟩
  exact ⟨hT.1.1, (M.hSWChordSlope a T ha hT).1⟩

/-- Ch. 2 §2.5 upward persistence: the paid-chord parameter set equals `⋃_{S ∈ 𝒮} (κ(S), ∞)`. -/
theorem paidChordParams_eq_iUnion_Ioi_kappa (M : Ch2VariationalModel) :
    paidChordParams M.v = ⋃ S ∈ paidSWChordSums M.v, Set.Ioi (kappa S) := by
  ext b
  simp only [Set.mem_iUnion, Set.mem_Ioi]
  constructor
  · rintro ⟨hb, h⟩
    obtain ⟨S, hc⟩ := M.hClassify b hb h
    exact ⟨S, ⟨b, hb, hc⟩, (M.hSWChordSlope b S hb hc).2⟩
  · rintro ⟨S, ⟨a, ha, hc⟩, hk⟩
    have hb := (kappa_nonneg_of_le_bound hc.1.1 (M.hSWChordSlope a S ha hc).1).trans_lt hk
    exact ⟨hb, paidSWChordAt_implies_paidTwoEndedChord
      ((continue_at_chord M ha hb.le hc hk.le).1 hk)⟩

/-- Ch. 2 Main Theorem (Unique Critical Threshold): `∃! a_* > 0` with `ℬ = (a_*, ∞)`,
given by `a_* = κ(S_*) ∈ (0.02949, 2)`, and no paid two-ended chord on `(0, a_*]`. -/
theorem unique_critical_threshold (M : Ch2VariationalModel) :
    let SStar := sSup (paidSWChordSums M.v)
    let aStar := kappa SStar
    0 < SStar ∧ SStar < Real.sqrt (2 / 3) ∧
    (2949 / 100000 : ℝ) < aStar ∧ aStar < 2 ∧
    paidChordParams M.v = Set.Ioi aStar ∧
    (∀ a' : ℝ, paidChordParams M.v = Set.Ioi a' → a' = aStar) ∧
    (∀ a ∈ Set.Ioc (0 : ℝ) aStar, ¬ HasPaidTwoEndedChord (M.v a)) := by
  dsimp only
  let T := paidSWChordSums M.v
  let S := sSup T
  let a := kappa S
  obtain ⟨hne, hbounds⟩ := chordSums_bounds M
  have hbd : BddAbove T := ⟨Real.sqrt (2 / 3), fun s hs => (hbounds s hs).2⟩
  have hS : 0 < S := by
    obtain ⟨s, hs⟩ := hne
    exact (hbounds s hs).1.trans_le (le_csSup hbd hs)
  have hSub : S ≤ Real.sqrt (2 / 3) := csSup_le hne fun s hs => (hbounds s hs).2
  have ha : 0 ≤ a := kappa_nonneg_of_le_bound hS hSub
  have hparams : paidChordParams M.v = Set.Ioi a := by
    rw [paidChordParams_eq_iUnion_Ioi_kappa]
    ext b
    simp only [Set.mem_iUnion, Set.mem_Ioi]
    constructor
    · rintro ⟨s, hs, hb⟩
      exact (kappa_strictAnti.antitoneOn (hbounds s hs).1 hS (le_csSup hbd hs)).trans_lt hb
    · intro hb
      have hcut := cutoff_lt_of_kappa_lt (ha.trans hb.le) hS hb
      obtain ⟨s, hs, hlt⟩ := exists_lt_of_lt_csSup hne hcut
      have ht := exclCutoff_spec_and_kappa_inv (ha.trans hb.le)
      exact ⟨s, hs, ht.2.2.2 ▸ kappa_strictAnti ht.1 (hbounds s hs).1 hlt⟩
  have hlarge : a < 2 := by
    have h : (2 : ℝ) ∈ paidChordParams M.v := ⟨by norm_num, M.hLargeParam 2 le_rfl⟩
    rwa [hparams] at h
  have hsmall : (2949 / 100000 : ℝ) < a := by
    by_contra! h
    have hcont : Continuous lowerBarrierB := by
      unfold lowerBarrierB exclCutoff
      fun_prop
    have hpos := lowerBarrierB_pos_on_Icc.2.2.1
    have hopen : IsOpen {x : ℝ | lowerBarrierB x > 0} :=
      isOpen_lt continuous_const hcont
    have hmem : (2949 / 100000 : ℝ) ∈ {x : ℝ | lowerBarrierB x > 0} := hpos
    have hcl : (2949 / 100000 : ℝ) ∈ closure (Set.Ioo (2949 / 100000 : ℝ) 2) := by
      rw [closure_Ioo (by norm_num : (2949 / 100000 : ℝ) ≠ 2)]
      exact ⟨le_rfl, by norm_num⟩
    obtain ⟨b, hbpos, hb⟩ := (mem_closure_iff.1 hcl) _ hopen hmem
    have hb' : b ∈ paidChordParams M.v := by
      rw [hparams]
      exact h.trans_lt hb.1
    exact (show 0 < lowerBarrierB b from hbpos).not_ge
      (M.hSmallBarrier b (by linarith [hb.1]) hb.2 hb'.2)
  have hStrict : S < Real.sqrt (2 / 3) := by
    refine lt_of_le_of_ne hSub ?_
    intro he
    obtain ⟨ht, _, hquad, hk⟩ := exclCutoff_spec_and_kappa_inv (a := 0) le_rfl
    have hsq : exclCutoff 0 ^ 2 = 2 / 3 := by linarith
    have hz : Real.sqrt (2 / 3) = exclCutoff 0 := by rw [← hsq, Real.sqrt_sq ht.le]
    have : a = 0 := by unfold a; rw [he, hz, hk]
    linarith
  refine ⟨hS, hStrict, hsmall, hlarge, hparams, ?_, ?_⟩
  · intro a' he
    exact (Set.Ioi_injective (hparams.symm.trans he)).symm
  · intro b hb hc
    have hh : b ∈ paidChordParams M.v := ⟨hb.1, hc⟩
    rw [hparams] at hh
    exact hb.2.not_gt hh

private theorem convex_interior_of_chord_and_offline {C : Set (ℝ × ℝ)} {S : ℝ}
    (hC : Convex ℝ C) (hS : 0 < S)
    (hleft : (0, S) ∈ C) (hright : (S, 0) ∈ C)
    {y : ℝ × ℝ} (hy : y ∈ C) (hoff : coordSum y ≠ S) :
    (interior C).Nonempty := by
  apply hC.interior_nonempty_iff_affineSpan_eq_top.mpr
  let P := affineSpan ℝ C
  change P = ⊤
  have hL : (0, S) ∈ P := subset_affineSpan ℝ C hleft
  have hR : (S, 0) ∈ P := subset_affineSpan ℝ C hright
  have hY : y ∈ P := subset_affineSpan ℝ C hy
  have hd₁ : (S, -S) ∈ P.direction := by
    convert AffineSubspace.vsub_mem_direction hR hL using 1
    exact Prod.ext (by change S = S - 0; ring) (by change -S = 0 - S; ring)
  have hd₂ : (y.1, y.2 - S) ∈ P.direction := by
    convert AffineSubspace.vsub_mem_direction hY hL using 1
    exact Prod.ext (by change y.1 = y.1 - 0; ring) rfl
  have hall (q : ℝ × ℝ) : q ∈ P.direction := by
    let t := (q.1 + q.2) / (coordSum y - S)
    let r := (q.1 - t * y.1) / S
    have ht : t * (coordSum y - S) = q.1 + q.2 :=
      div_mul_cancel₀ _ (sub_ne_zero.mpr hoff)
    have hr : r * S = q.1 - t * y.1 := div_mul_cancel₀ _ hS.ne'
    have he : r • (S, -S) + t • (y.1, y.2 - S) = q := by
      apply Prod.ext
      · change r * S + t * y.1 = q.1
        linarith only [hr]
      · change r * (-S) + t * (y.2 - S) = q.2
        unfold coordSum at ht
        linarith only [hr, ht, show
          r * (-S) + t * (y.2 - S) = -(r * S) + t * (y.1 + y.2 - S) - t * y.1 by ring]
    rw [← he]
    exact P.direction.add_mem (P.direction.smul_mem r hd₁) (P.direction.smul_mem t hd₂)
  apply top_unique
  intro z _
  have hz := AffineSubspace.vadd_mem_of_mem_direction (hall (z -ᵥ (0, S))) hL
  rwa [vsub_vadd] at hz

/-- Ch. 2 §2.7 outer-endpoint attainment: for every `A > a_*`, `C_{S_*}` itself is a paid SW chord for `v_A`. -/
theorem maximal_chord_attained_above_threshold (M : Ch2VariationalModel)
    {A : ℝ} (hA : kappa (sSup (paidSWChordSums M.v)) < A) :
    HasPaidSWChordAt (M.v A) (sSup (paidSWChordSums M.v)) := by
  let T := paidSWChordSums M.v
  let S := sSup T
  change HasPaidSWChordAt (M.v A) S
  have hthreshold := unique_critical_threshold M
  dsimp only at hthreshold
  obtain ⟨hS, hSub, hcrit, _, _, _, _⟩ := hthreshold
  have hS1 : S < 1 := hSub.trans (Real.sqrt_lt (by norm_num) (by norm_num) |>.2 (by norm_num))
  have hA0 : 0 < A := by linarith
  have ht : exclCutoff A < S := cutoff_lt_of_kappa_lt hA0.le hS hA
  obtain ⟨hne, hbounds⟩ := chordSums_bounds M
  have hbd : BddAbove T := ⟨Real.sqrt (2 / 3), fun s hs => (hbounds s hs).2⟩
  have hdata (s : ℝ) (hs : s ∈ T) (hcut : exclCutoff A < s) :
      (∀ y ∈ swTriangle s, M.v A y = innerProfile A (coordSum y)) ∧
      (∀ y ∈ unitClosedSquare, s < coordSum y →
        innerProfile A s + innerProfileDeriv A s * (coordSum y - s) < M.v A y) := by
    have hbound := hbounds s hs
    obtain ⟨a, ha, hc⟩ := hs
    have hk : kappa s < A := by
      have hi := exclCutoff_spec_and_kappa_inv hA0.le
      exact hi.2.2.2 ▸ kappa_strictAnti hi.1 hbound.1 hcut
    exact M.hInnerEq A s hA0 ((continue_at_chord M ha hA0.le hc hk.le).1 hk) hbound.2
  have hneBot : Filter.NeBot (𝓝[T] S) :=
    mem_closure_iff_nhdsWithin_neBot.mp (csSup_mem_closure hne hbd)
  have hnear : ∀ᶠ s in 𝓝[T] S, s ∈ T ∧ exclCutoff A < s := by
    exact (show ∀ᶠ s in 𝓝[T] S, s ∈ T from self_mem_nhdsWithin).and
      (nhdsWithin_le_nhds (Ioi_mem_nhds ht))
  obtain ⟨hd, _, _, hp, _⟩ := innerProfile_hasDerivAt_and_convex hA0.le
  have hcont : Continuous (innerProfile A) := continuous_iff_continuousAt.mpr
    fun s => (hd s).continuousAt
  have hins : ∀ y ∈ unitClosedSquare, coordSum y ≤ S → M.v A y = innerProfile A (coordSum y) := by
    intro y hy hs
    rcases hs.lt_or_eq with hs | hs
    · obtain ⟨s, hs', hlt⟩ := exists_lt_of_lt_csSup hne (max_lt ht hs)
      exact (hdata s hs' ((le_max_left _ _).trans_lt hlt)).1 y
        ⟨hy, ((le_max_right _ _).trans_lt hlt).le⟩
    · let radial := fun s : ℝ => (s / S) • y
      have hc : Continuous radial := by dsimp [radial]; fun_prop
      have hrS : radial S = y := by
        have hS0 : S ≠ 0 := hS.ne'
        simp [radial, hS0]
      have hm : Set.MapsTo radial T unitClosedSquare := by
        intro s hs'
        have h0 := (hbounds s hs').1
        have hle : s ≤ S := le_csSup hbd hs'
        have hq0 := div_nonneg h0.le hS.le
        have hq1 := (div_le_one hS).2 hle
        have h := (M.hConv A hA0).1
          (show (0 : ℝ × ℝ) ∈ unitClosedSquare from ⟨⟨le_rfl, zero_le_one⟩, ⟨le_rfl, zero_le_one⟩⟩)
          hy (sub_nonneg.mpr hq1) hq0 (show (1 - s / S) + s / S = 1 by ring)
        simpa [radial] using h
      have hv : ContinuousWithinAt (fun s => M.v A (radial s)) T S :=
        ((M.hCont A hA0) (radial S) (hrS ▸ hy)).comp hc.continuousAt.continuousWithinAt hm
      have he : ∀ᶠ s in 𝓝[T] S, M.v A (radial s) = innerProfile A s := by
        filter_upwards [hnear] with s hs'
        have hsum : coordSum (radial s) = s := by
          change s / S * y.1 + s / S * y.2 = s
          rw [← mul_add, show y.1 + y.2 = S from hs, div_mul_cancel₀ _ hS.ne']
        simpa only [hsum] using (hdata s hs'.1 hs'.2).1 (radial s) ⟨hm hs'.1, hsum.le⟩
      have heq := tendsto_nhds_unique_of_eventuallyEq hv hcont.continuousAt.continuousWithinAt he
      simpa only [hrS, hs] using heq
  let p := innerProfileDeriv A S
  let L := fun y => innerProfile A S + p * (coordSum y - S)
  have hsupp : ∀ y ∈ unitClosedSquare, L y ≤ M.v A y := by
    intro y hy
    rcases lt_trichotomy (coordSum y) S with hlt | he | hgt
    · rw [hins y hy hlt.le]
      exact (innerProfile_strict_tangent hA0.le ht hlt).le
    · rw [hins y hy he.le]
      simp [L, he]
    · let f := fun s => innerProfile A s + (A - kappa s) * (coordSum y - s)
      have hkcont : ContinuousAt kappa S := by unfold kappa; fun_prop (disch := positivity)
      have hf : ContinuousAt f S := by dsimp [f]; fun_prop
      have hpS : p = A - kappa S := by
        dsimp [p]
        rw [innerProfileDeriv, ite_eq_right ht.not_ge, kappa]
        ring
      change innerProfile A S + p * (coordSum y - S) ≤ M.v A y
      rw [hpS]
      refine le_of_tendsto (hf.continuousWithinAt (s := T)) ?_
      filter_upwards [hnear] with s hs'
      have hExt := (hdata s hs'.1 hs'.2).2 y hy ((le_csSup hbd hs'.1).trans_lt hgt)
      have hp' : innerProfileDeriv A s = A - kappa s := by
        rw [innerProfileDeriv, ite_eq_right hs'.2.not_ge, kappa]
        ring
      rw [hp'] at hExt
      exact hExt.le
  let c := innerProfile A S - p * S
  let C := affineContactSet (M.v A) c (p, p)
  have hplane (y : ℝ × ℝ) : c + p * y.1 + p * y.2 = L y := by
    dsimp [c, L, coordSum]
    ring
  have hsupp' : IsSupportingAffine (M.v A) c (p, p) := by
    intro y hy
    change c + p * y.1 + p * y.2 ≤ M.v A y
    rw [hplane]
    exact hsupp y hy
  have hp0 : 0 < p := (hp S ht).1
  refine ⟨⟨hS, hS1⟩, c, p, hp0, ?_, hsupp', ?_⟩
  · simpa [c] using (hp S ht).2
  have hchord : swChord S ⊆ C := by
    intro y hy
    change y ∈ unitClosedSquare ∧ M.v A y = c + p * y.1 + p * y.2
    refine ⟨hy.1, ?_⟩
    rw [hplane, hins y hy.1 hy.2.le]
    have he : coordSum y = S := hy.2
    simp [L, he]
  refine Set.Subset.antisymm ?_ hchord
  intro y hy
  refine ⟨hy.1, ?_⟩
  by_contra hne'
  have hc : Convex ℝ C := by
    intro x hx z hz u w hu hw huw
    have hcv := M.hConv A hA0
    have hq := hcv.1 hx.1 hz.1 hu hw huw
    refine ⟨hq, le_antisymm ?_ (hsupp' _ hq)⟩
    have hle := hcv.2 hx.1 hz.1 hu hw huw
    simp only [smul_eq_mul] at hle
    rw [hx.2, hz.2] at hle
    convert hle using 1
    change c + p * (u * x.1 + w * z.1) + p * (u * x.2 + w * z.2) =
      u * (c + p * x.1 + p * x.2) + w * (c + p * z.1 + p * z.2)
    rw [show w = 1 - u by linarith]
    ring
  have hi := convex_interior_of_chord_and_offline hc hS
    (hchord (show (0, S) ∈ swChord S from
      ⟨⟨⟨le_rfl, zero_le_one⟩, ⟨hS.le, hS1.le⟩⟩, zero_add _⟩))
    (hchord (show (S, 0) ∈ swChord S from
      ⟨⟨⟨hS.le, hS1.le⟩, ⟨le_rfl, zero_le_one⟩⟩, add_zero _⟩)) hy hne'
  have hz := M.hNoPaid2DFace A hA0 c (p, p) (fun he => hp0.ne' (congrArg Prod.fst he)) hsupp'
  exact hi.ne_empty hz

/-- Ch. 2 §2.7 critical zero set: at threshold `a_*`, `{v_{a_*} = 0}` equals `swTriangle S_*`. -/
theorem critical_zeroSet_eq_swTriangle (M : Ch2VariationalModel) :
    let SStar := sSup (paidSWChordSums M.v)
    let aStar := kappa SStar
    {y ∈ unitClosedSquare | M.v aStar y = 0} = swTriangle SStar := by
  dsimp only
  have h := unique_critical_threshold M
  dsimp only at h
  have hc := maximal_chord_attained_above_threshold M h.2.2.2.1
  exact (continue_at_chord M (by norm_num)
    (by linarith [h.2.2.1]) hc le_rfl).2 rfl

end F06FormalEconLab.Ch2
