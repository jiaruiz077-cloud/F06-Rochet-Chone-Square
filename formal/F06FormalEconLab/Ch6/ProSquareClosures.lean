import F06FormalEconLab.Ch6.MarginalProfitDefs
import F06FormalEconLab.Ch6.MarginalProfitCore

namespace F06FormalEconLab.Ch6
open MeasureTheory
open F06FormalEconLab.Ch2

/-- Ch. 6 Pro §2.1 1D equal-quantity sum-variable density `h(s) = s` on `(0, 1)`, `2 - s` on `(1, 2)`. -/
noncomputable def diagDensity (s : ℝ) : ℝ :=
  if s ≤ 0 then 0 else if s ≤ 1 then s else if s < 2 then 2 - s else 0

/-- Ch. 6 Pro §2.1 1D equal-quantity virtual surplus `m(s) = 3s/4 - 1/(2s)` on `(0, 1]`, `3s/4 - 1/2` on `(1, 2)`. -/
noncomputable def diagVirtualVal (s : ℝ) : ℝ :=
  if s ≤ 1 then 3 * s / 4 - 1 / (2 * s) else 3 * s / 4 - 1 / 2

/-- Pro §2.1 exact integral of `2(a + m(s)) h(s)` on `(t_a, 2)`: proves directly inside Lean that
the equal-quantity envelope integrand `(2 ∫_{t_a}^2 (a + m(s)) h(s) ds)` equals
`ch6MarginalProfitLowerBound a = 2a + a t_a^2 + t_a^3` for all `a ≥ 0` (including `a = 0`!). -/
theorem pro_diagBundle_envelope_integral_eq_marginal_lower_bound
    {a : ℝ} (ha : 0 ≤ a) :
    let t := exclCutoff a
    2 * ((∫ s in t..1, (a + (3 * s / 4 - 1 / (2 * s))) * s) +
      (∫ s in (1 : ℝ)..2, (a + (3 * s / 4 - 1 / 2)) * (2 - s))) =
      ch6MarginalProfitLowerBound a := by
  intro t
  obtain ⟨ht0, _, hq, _⟩ := exclCutoff_spec_and_kappa_inv ha
  have ht1 : t < 1 := by
    have hsq : t ^ 2 < 1 := by
      have : (3 / 2) * t ^ 2 ≤ 1 := by nlinarith [mul_nonneg ha ht0.le]
      linarith
    nlinarith [sq_nonneg t]
  have h1 : (∫ s in t..1, (a + (3 * s / 4 - 1 / (2 * s))) * s) =
      (a / 2 + 1 / 4 - 1 / 2) - (a * t ^ 2 / 2 + t ^ 3 / 4 - t / 2) := by
    have hd : ∀ s ∈ Set.uIcc t 1, HasDerivAt
        (fun x => a * x ^ 2 / 2 + x ^ 3 / 4 - x / 2)
        ((a + (3 * s / 4 - 1 / (2 * s))) * s) s := by
      intro s hs
      have hs0 : 0 < s := by
        rw [Set.uIcc_of_le ht1.le] at hs
        exact ht0.trans_le hs.1
      have hx := hasDerivAt_id s
      have hd0 := (((((hx.pow 2).const_mul a).div_const 2).add
        (((hx.pow 3).div_const 4))).sub (hx.div_const 2))
      convert hd0 using 1
      · funext x; dsimp
      · dsimp
        field_simp [hs0.ne']
        ring
    have hint : IntervalIntegrable (fun s => (a + (3 * s / 4 - 1 / (2 * s))) * s) volume t 1 := by
      refine ContinuousOn.intervalIntegrable_of_Icc ht1.le ?_
      refine ContinuousOn.mul ?_ continuousOn_id
      refine continuousOn_const.add ?_
      refine ((continuousOn_id.const_mul (3 : ℝ)).div_const 4).sub ?_
      exact continuousOn_const.div (continuousOn_id.const_mul 2) fun x hx =>
        mul_ne_zero two_ne_zero (ht0.trans_le hx.1).ne'
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd hint]
    ring
  have h2 : (∫ s in (1 : ℝ)..2, (a + (3 * s / 4 - 1 / 2)) * (2 - s)) = a / 2 + 1 / 4 := by
    have hd : ∀ s ∈ Set.uIcc (1 : ℝ) 2, HasDerivAt
        (fun x => a * (2 * x - x ^ 2 / 2) + x ^ 2 - x ^ 3 / 4 - x)
        ((a + (3 * s / 4 - 1 / 2)) * (2 - s)) s := by
      intro s _
      have hx := hasDerivAt_id s
      have hd0 := (((((hx.const_mul 2).sub ((hx.pow 2).div_const 2)).const_mul a).add
        (hx.pow 2)).sub ((hx.pow 3).div_const 4)).sub hx
      convert hd0 using 1
      · funext x; dsimp
      · dsimp; ring
    have hint : IntervalIntegrable (fun s => (a + (3 * s / 4 - 1 / 2)) * (2 - s)) volume 1 2 :=
      (show Continuous (fun s : ℝ => (a + (3 * s / 4 - 1 / 2)) * (2 - s)) by fun_prop).intervalIntegrable 1 2
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd hint]
    ring
  rw [h1, h2]
  unfold ch6MarginalProfitLowerBound
  change 2 * (a / 2 + 1 / 4 - 1 / 2 - (a * t ^ 2 / 2 + t ^ 3 / 4 - t / 2) + (a / 2 + 1 / 4)) =
    2 * a + a * t ^ 2 + t ^ 3
  have hqt : (3 / 2 : ℝ) * t ^ 2 + 2 * a * t = 1 := hq
  have hqt3 : (3 / 2 : ℝ) * t ^ 3 + 2 * a * t ^ 2 = t := by nlinarith
  linarith

/-- Exact Pro §2.2 integral construction yielding the `1 / 54` differentiation premium lower
bound `F(a) ≥ 1 / 54` (`2 ∫_{1/3}^1 (3d - 1)² (1 - d) / 16 dd = 1 / 54`). -/
theorem pro_diff_premium_integral_eq_one_over_54 :
    2 * (∫ d in (1 / 3 : ℝ)..1, (3 * d - 1) ^ 2 * (1 - d) / 16) = 1 / 54 := by
  have hd : ∀ d ∈ Set.uIcc (1 / 3 : ℝ) 1, HasDerivAt
      (fun x : ℝ => ((-9 : ℝ) * x ^ 4 / 4 + 5 * x ^ 3 - 7 * x ^ 2 / 2 + x) / 16)
      ((3 * d - 1) ^ 2 * (1 - d) / 16) d := by
    intro d _
    have hx := hasDerivAt_id d
    have hd0 := (((((((hx.pow 4).const_mul (-9)).div_const 4).add
      ((hx.pow 3).const_mul 5)).sub (((hx.pow 2).const_mul 7).div_const 2)).add hx).div_const 16)
    convert hd0 using 1
    · funext x; dsimp
    · dsimp; ring
  have hint : IntervalIntegrable (fun d => (3 * d - 1) ^ 2 * (1 - d) / 16) volume (1 / 3) 1 :=
    (show Continuous (fun d : ℝ => (3 * d - 1) ^ 2 * (1 - d) / 16) by fun_prop).intervalIntegrable (1 / 3) 1
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd hint]
  norm_num

/-- Pro §2.1 & §11 elimination of `hZeroAreaLeOneThird` (`Ch6FirstMomentIdentity`):
from `(ch6Mu a Z).toReal = 1`, `3 |Z ∩ Q| ≤ μ_a(Z) = 1`, hence `|Z ∩ Q| ≤ 1 / 3`. -/
theorem pro_zeroArea_le_oneThird_of_muMassOne
    {a : ℝ} (_ha : 0 ≤ a) {Z : Set (ℝ × ℝ)}
    (hZmeas : MeasurableSet Z)
    (hMassOne : (ch6Mu a Z).toReal = 1) :
    volume (Z ∩ unitOpenSquare) ≤ ENNReal.ofReal (1 / 3) := by
  have hMuLe : ENNReal.ofReal 3 * volume (Z ∩ unitOpenSquare) ≤ ch6Mu a Z := by
    calc ENNReal.ofReal 3 * volume (Z ∩ unitOpenSquare)
        = (ENNReal.ofReal 3 • volume.restrict unitOpenSquare) Z := by
          rw [smul_apply, Measure.restrict_apply hZmeas]
          rfl
      _ ≤ ch6Mu a Z := by
          unfold ch6Mu
          exact le_add_of_le_of_nonneg (le_add_of_le_of_nonneg le_rfl bot_le) bot_le
  have hFin : ch6Mu a Z ≠ ⊤ := by
    by_contra htop
    rw [htop] at hMassOne
    simp at hMassOne
  have hToReal : (ENNReal.ofReal 3 * volume (Z ∩ unitOpenSquare)).toReal ≤ 1 := by
    rw [← hMassOne]
    exact ENNReal.toReal_mono hFin hMuLe
  have hVolFin : volume (Z ∩ unitOpenSquare) ≠ ⊤ := by
    have hQ : volume unitOpenSquare = 1 := by
      simp [unitOpenSquare, Measure.volume_eq_prod]
    have hle := measure_mono (μ := volume) (Set.inter_subset_right (s := Z) (t := unitOpenSquare))
    rw [hQ] at hle
    exact ne_top_of_le_ne_top ENNReal.one_ne_top hle
  rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (by norm_num)] at hToReal
  rw [← ENNReal.ofReal_toReal hVolFin]
  exact ENNReal.ofReal_le_ofReal (by linarith)

/-- Pro §2.3 Proposition 4.2 geometric intercept stability lower bound:
for any `a ≥ 0` and intercept `0 ≤ c ≤ t_a` enclosing `Z ⊆ [0, c]²` with `μ_a(Z) = 1`,
necessarily `t_a ≤ 2 c` (`T_{t_a} \ [0, c]²` contains two disjoint corner right triangles of leg
`δ = t_a - c`) whose exact `μ_a`-weighted distance integral equals `δ³ + a δ²`. -/
theorem pro_exclusion_intercept_stability
    {a c : ℝ} (ha : 0 ≤ a) (_hc0 : 0 ≤ c)
    (hMuBox : 1 ≤ 3 * c ^ 2 + 2 * a * c) :
    let t := exclCutoff a
    c ≤ t →
    let δ := t - c
    t ≤ 2 * c ∧
    δ ^ 3 + a * δ ^ 2 =
      2 * (3 * (∫ x in (0 : ℝ)..δ, ∫ y in (0 : ℝ)..(δ - x), (δ - (x + y))) +
        a * (∫ x in (0 : ℝ)..δ, (δ - x))) := by
  intro t hct δ
  obtain ⟨ht0, _, hq, _⟩ := exclCutoff_spec_and_kappa_inv ha
  have hle : t ≤ 2 * c := by
    by_contra! hbad
    have hsq : 4 * c ^ 2 < t ^ 2 := by nlinarith
    nlinarith
  have hInner : ∀ x ∈ Set.Icc (0 : ℝ) δ,
      (∫ y in (0 : ℝ)..(δ - x), (δ - (x + y))) = (δ - x) ^ 2 / 2 := by
    intro x _
    have hd : ∀ y ∈ Set.uIcc (0 : ℝ) (δ - x), HasDerivAt
        (fun u : ℝ => -(δ - x - u) ^ 2 / 2) (δ - (x + y)) y := by
      intro y _
      have hy := hasDerivAt_id y
      have hd0 := ((((hasDerivAt_const y (δ - x)).sub hy).pow 2).neg).div_const 2
      convert hd0 using 1
      · funext u; dsimp
      · dsimp; ring
    have hint : IntervalIntegrable (fun y => δ - (x + y)) volume 0 (δ - x) :=
      (show Continuous (fun y : ℝ => δ - (x + y)) by fun_prop).intervalIntegrable 0 (δ - x)
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd hint]
    ring
  have hδ0 : 0 ≤ δ := sub_nonneg.mpr hct
  have hOuter1 : (∫ x in (0 : ℝ)..δ, ∫ y in (0 : ℝ)..(δ - x), (δ - (x + y))) = δ ^ 3 / 6 := by
    have hcongr : (∫ x in (0 : ℝ)..δ, ∫ y in (0 : ℝ)..(δ - x), (δ - (x + y))) =
        ∫ x in (0 : ℝ)..δ, (δ - x) ^ 2 / 2 := by
      apply intervalIntegral.integral_congr
      intro x hx
      rw [Set.uIcc_of_le hδ0] at hx
      exact hInner x hx
    rw [hcongr]
    have hd : ∀ x ∈ Set.uIcc (0 : ℝ) δ, HasDerivAt (fun u : ℝ => -(δ - u) ^ 3 / 6) ((δ - x) ^ 2 / 2) x := by
      intro x _
      have hx := hasDerivAt_id x
      have hd0 := ((((hasDerivAt_const x δ).sub hx).pow 3).neg).div_const 6
      convert hd0 using 1
      · funext u; dsimp
      · dsimp; ring
    have hint : IntervalIntegrable (fun x => (δ - x) ^ 2 / 2) volume 0 δ :=
      (show Continuous (fun x : ℝ => (δ - x) ^ 2 / 2) by fun_prop).intervalIntegrable 0 δ
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd hint]
    ring
  have hOuter2 : (∫ x in (0 : ℝ)..δ, (δ - x)) = δ ^ 2 / 2 := by
    have hd : ∀ x ∈ Set.uIcc (0 : ℝ) δ, HasDerivAt (fun u : ℝ => -(δ - u) ^ 2 / 2) (δ - x) x := by
      intro x _
      have hx := hasDerivAt_id x
      have hd0 := ((((hasDerivAt_const x δ).sub hx).pow 2).neg).div_const 2
      convert hd0 using 1
      · funext u; dsimp
      · dsimp; ring
    have hint : IntervalIntegrable (fun x => δ - x) volume 0 δ :=
      (show Continuous (fun x : ℝ => δ - x) by fun_prop).intervalIntegrable 0 δ
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd hint]
    ring
  rw [hOuter1, hOuter2]
  exact ⟨hle, by ring⟩

end F06FormalEconLab.Ch6
