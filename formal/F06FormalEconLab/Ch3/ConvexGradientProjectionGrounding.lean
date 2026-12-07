import F06FormalEconLab.Ch3.ProjectionCertDefs
import F06FormalEconLab.Ch3.ProjectionCertCore
import F06FormalEconLab.Ch2.RochetChoneVariational
import F06FormalEconLab.Ch2.VariationalGrounding
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.InnerProductSpace.Convex
import Mathlib.Analysis.Calculus.FDeriv.Measurable

namespace F06FormalEconLab.Ch3
open MeasureTheory Filter
open scoped Topology
open F06FormalEconLab.Ch2

/-- Concrete Hilbert space `L^2(D_r; ℝ^2)` on the exterior pentagon `D_r = {y ∈ (0,1)^2 | y₁ + y₂ > r}`. -/
noncomputable abbrev Ch3PentagonL2 (r : ℝ) :=
  MeasureTheory.Lp (EuclideanSpace ℝ (Fin 2)) 2 (volume.restrict (pentagonDomain r))

/-- Canonical isometric embedding `ℝ × ℝ → EuclideanSpace ℝ (Fin 2)`. -/
noncomputable def toEuclid2 (p : ℝ × ℝ) : EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2 ![p.1, p.2]

@[simp] lemma toEuclid2_apply_zero (p : ℝ × ℝ) : (toEuclid2 p).ofLp 0 = p.1 := rfl

@[simp] lemma toEuclid2_apply_one (p : ℝ × ℝ) : (toEuclid2 p).ofLp 1 = p.2 := rfl

@[simp] lemma toEuclid2_zero : toEuclid2 (0, 0) = 0 := by
  ext i; fin_cases i <;> rfl

@[simp] lemma toEuclid2_add (p q : ℝ × ℝ) :
    toEuclid2 (p.1 + q.1, p.2 + q.2) = toEuclid2 p + toEuclid2 q := by
  ext i; fin_cases i <;> rfl

@[simp] lemma toEuclid2_smul (c : ℝ) (p : ℝ × ℝ) :
    toEuclid2 (c * p.1, c * p.2) = c • toEuclid2 p := by
  ext i; fin_cases i <;> simp [toEuclid2, smul_eq_mul]

@[simp] lemma toEuclid2_sub (p q : ℝ × ℝ) :
    toEuclid2 (p.1 - q.1, p.2 - q.2) = toEuclid2 p - toEuclid2 q := by
  ext i; fin_cases i <;> rfl

lemma toEuclid2_inner (p q : ℝ × ℝ) :
    inner ℝ (toEuclid2 p) (toEuclid2 q) = p.1 * q.1 + p.2 * q.2 := by
  rw [PiLp.inner_apply, Fin.sum_univ_two]
  simp only [toEuclid2_apply_zero, toEuclid2_apply_one, RCLike.inner_apply, conj_trivial]
  ring

lemma toEuclid2_norm_sq (p : ℝ × ℝ) :
    ‖toEuclid2 p‖ ^ 2 = p.1 ^ 2 + p.2 ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, toEuclid2_inner]
  ring

/-- Auxiliary divergence-`1` exterior vector field `W(y) = F(y) - y`. -/
noncomputable def ch3AuxDivField (y : ℝ × ℝ) : ℝ × ℝ :=
  ((ch3FieldF y).1 - y.1, (ch3FieldF y).2 - y.2)

/-- Parameter-`a` shifted target vector field `f_a(y) = F(y) + a e` in `L^2(D_r; ℝ^2)`. -/
noncomputable def ch3TargetField (a : ℝ) (y : ℝ × ℝ) : ℝ × ℝ :=
  ((ch3FieldF y).1 + a, (ch3FieldF y).2 + a)

/-- At `a = kappa b = -ch3BandSlope b`, `ch3TargetField (kappa b)` equals `ch3ShiftedField b` identically. -/
theorem ch3TargetField_kappa_eq_shifted (b : ℝ) (y : ℝ × ℝ) :
    ch3TargetField (kappa b) y = ch3ShiftedField b y := by
  ext <;> dsimp [ch3TargetField, ch3ShiftedField, kappa, ch3BandSlope] <;> ring

/-- Exact geometric verification of `W(y) = F(y) - y`:
1. Vanishing normal component on all four outer walls `(0, 1) × {0, 1}` and `{0, 1} × (0, 1)`;
2. Continuity of total normal trace `W₁ + W₂ = -1/2` across the seam `y₁ + y₂ = 1`;
3. Exact divergence `∂₁W₁ + ∂₂W₂ = 1` on both open pieces `{y₁ + y₂ < 1}` and `{1 < y₁ + y₂}` of `D_r`. -/
theorem ch3FieldF_outer_wall_zero_flux_and_div_one (r : ℝ) :
    (∀ y₂ ∈ Set.Ioo (0 : ℝ) 1,
      (ch3AuxDivField (0, y₂)).1 = 0 ∧ (ch3AuxDivField (1, y₂)).1 = 0) ∧
    (∀ y₁ ∈ Set.Ioo (0 : ℝ) 1,
      (ch3AuxDivField (y₁, 0)).2 = 0 ∧ (ch3AuxDivField (y₁, 1)).2 = 0) ∧
    (∀ y : ℝ × ℝ, y.1 + y.2 = 1 →
      ((3 / 2 - 1 / (y.1 + y.2) ^ 2) * y.1 - y.1) +
        ((3 / 2 - 1 / (y.1 + y.2) ^ 2) * y.2 - y.2) = -1 / 2 ∧
      ((3 * y.1 - 1) / 2 - y.1) + ((3 * y.2 - 1) / 2 - y.2) = -1 / 2) ∧
    (∀ y ∈ pentagonDomain r, 0 < y.1 + y.2 → y.1 + y.2 < 1 →
      ∃ d₁ d₂ : ℝ,
        HasDerivAt (fun t => (ch3AuxDivField (t, y.2)).1) d₁ y.1 ∧
        HasDerivAt (fun t => (ch3AuxDivField (y.1, t)).2) d₂ y.2 ∧
        d₁ + d₂ = 1) ∧
    (∀ y ∈ pentagonDomain r, 1 < y.1 + y.2 →
      ∃ d₁ d₂ : ℝ,
        HasDerivAt (fun t => (ch3AuxDivField (t, y.2)).1) d₁ y.1 ∧
        HasDerivAt (fun t => (ch3AuxDivField (y.1, t)).2) d₂ y.2 ∧
        d₁ + d₂ = 1) := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro y₂ hy₂
    have h0 : (0 : ℝ) + y₂ < 1 := by linarith [hy₂.2]
    have h1 : ¬ ((1 : ℝ) + y₂ < 1) := by linarith [hy₂.1]
    dsimp [ch3AuxDivField, ch3FieldF]
    simp only [h0, h1, ite_true, ite_false]
    constructor <;> ring
  · intro y₁ hy₁
    have h0 : y₁ + (0 : ℝ) < 1 := by linarith [hy₁.2]
    have h1 : ¬ (y₁ + (1 : ℝ) < 1) := by linarith [hy₁.1]
    dsimp [ch3AuxDivField, ch3FieldF]
    simp only [h0, h1, ite_true, ite_false]
    constructor <;> ring
  · intro y hy
    constructor
    · rw [hy]; linear_combination -hy / 2
    · linear_combination hy / 2
  · intro y _hy hpos hlt1
    let S := y.1 + y.2
    have hSne : S ≠ 0 := hpos.ne'
    let d₁ := 1 / 2 - 1 / S ^ 2 + 2 * y.1 / S ^ 3
    let d₂ := 1 / 2 - 1 / S ^ 2 + 2 * y.2 / S ^ 3
    refine ⟨d₁, d₂, ?_, ?_, ?_⟩
    · have ho₁ : IsOpen ((fun t : ℝ => t + y.2) ⁻¹' Set.Ioo (0 : ℝ) 1) :=
        isOpen_Ioo.preimage (continuous_id.add continuous_const)
      have hInv : HasDerivAt (fun t : ℝ => ((1 / 2 : ℝ) - ((t + y.2) ^ 2)⁻¹) * t) d₁ y.1 := by
        have hs : HasDerivAt (fun t : ℝ => t + y.2) 1 y.1 :=
          ((hasDerivAt_id y.1).add_const y.2).congr_deriv (by ring)
        have hp2 : HasDerivAt (fun t : ℝ => (t + y.2) ^ 2) (2 * S) y.1 :=
          (hs.pow 2).congr_deriv (by dsimp [S]; ring)
        have hS2ne : S ^ 2 ≠ 0 := pow_ne_zero 2 hSne
        have hInv2 : HasDerivAt (fun t : ℝ => ((t + y.2) ^ 2)⁻¹) (-(2 * S) / (S ^ 2) ^ 2) y.1 :=
          hp2.inv hS2ne
        have hSub : HasDerivAt (fun t : ℝ => (1 / 2 : ℝ) - ((t + y.2) ^ 2)⁻¹)
            (0 - (-(2 * S) / (S ^ 2) ^ 2)) y.1 :=
          (hasDerivAt_const y.1 (1 / 2 : ℝ)).sub hInv2
        have hMul := hSub.mul (hasDerivAt_id y.1)
        refine hMul.congr_deriv ?_
        dsimp [d₁, S]
        field_simp [hSne]
        ring
      refine hInv.congr_of_eventuallyEq ?_
      filter_upwards [ho₁.mem_nhds ⟨hpos, hlt1⟩] with t ht
      dsimp [ch3AuxDivField, ch3FieldF]
      simp only [ht.2, ite_true]
      ring
    · have ho₂ : IsOpen ((fun t : ℝ => y.1 + t) ⁻¹' Set.Ioo (0 : ℝ) 1) :=
        isOpen_Ioo.preimage (continuous_const.add continuous_id)
      have hInv : HasDerivAt (fun t : ℝ => ((1 / 2 : ℝ) - ((y.1 + t) ^ 2)⁻¹) * t) d₂ y.2 := by
        have hs : HasDerivAt (fun t : ℝ => y.1 + t) 1 y.2 :=
          ((hasDerivAt_id y.2).const_add y.1).congr_deriv (by ring)
        have hp2 : HasDerivAt (fun t : ℝ => (y.1 + t) ^ 2) (2 * S) y.2 :=
          (hs.pow 2).congr_deriv (by dsimp [S]; ring)
        have hS2ne : S ^ 2 ≠ 0 := pow_ne_zero 2 hSne
        have hInv2 : HasDerivAt (fun t : ℝ => ((y.1 + t) ^ 2)⁻¹) (-(2 * S) / (S ^ 2) ^ 2) y.2 :=
          hp2.inv hS2ne
        have hSub : HasDerivAt (fun t : ℝ => (1 / 2 : ℝ) - ((y.1 + t) ^ 2)⁻¹)
            (0 - (-(2 * S) / (S ^ 2) ^ 2)) y.2 :=
          (hasDerivAt_const y.2 (1 / 2 : ℝ)).sub hInv2
        have hMul := hSub.mul (hasDerivAt_id y.2)
        refine hMul.congr_deriv ?_
        dsimp [d₂, S]
        field_simp [hSne]
        ring
      refine hInv.congr_of_eventuallyEq ?_
      filter_upwards [ho₂.mem_nhds ⟨hpos, hlt1⟩] with t ht
      dsimp [ch3AuxDivField, ch3FieldF]
      simp only [ht.2, ite_true]
      ring
    · dsimp [d₁, d₂, S]
      field_simp [hSne]
      ring
  · intro y _hy hgt1
    refine ⟨1 / 2, 1 / 2, ?_, ?_, by norm_num⟩
    · have ho₁ : IsOpen {t : ℝ | 1 < t + y.2} := by
        have hContR : Continuous (fun t : ℝ => t + y.2) := continuous_id.add continuous_const
        exact isOpen_lt continuous_const hContR
      have hAff : HasDerivAt (fun t : ℝ => (t - 1) / 2) (1 / 2) y.1 := by
        simpa using ((hasDerivAt_id y.1).sub_const 1).div_const 2
      refine hAff.congr_of_eventuallyEq ?_
      filter_upwards [ho₁.mem_nhds hgt1] with t ht
      dsimp [ch3AuxDivField, ch3FieldF]
      simp only [not_lt.mpr ht.le, ite_false]
      ring
    · have ho₂ : IsOpen {t : ℝ | 1 < y.1 + t} := by
        have hContL : Continuous (fun t : ℝ => y.1 + t) := continuous_const.add continuous_id
        exact isOpen_lt continuous_const hContL
      have hAff : HasDerivAt (fun t : ℝ => (t - 1) / 2) (1 / 2) y.2 := by
        simpa using ((hasDerivAt_id y.2).sub_const 1).div_const 2
      refine hAff.congr_of_eventuallyEq ?_
      filter_upwards [ho₂.mem_nhds hgt1] with t ht
      dsimp [ch3AuxDivField, ch3FieldF]
      simp only [not_lt.mpr ht.le, ite_false]
      ring

/-!
## 1. Free Convex-Gradient Cone `K_r` vs. Clamped Zero-Trace Subcone `C_r^{clamp} ⊊ K_r`
-/

/-- Paper Ch. 3 Lipschitz core of the **true free convex-gradient cone** on `D_r`:
gradients of ALL Lipschitz convex functions `u` on `[0, 1]^2` — **NO** nonnegativity constraint
and **NO** zero-on-`T_r` trace constraint (so e.g. `u(y) = -(y₁ + y₂)` with `∇u = (-1, -1)` is included). -/
def ch3FreeConvexGradConeLip (r : ℝ) : Set (Ch3PentagonL2 r) :=
  {g | ∃ u : ℝ × ℝ → ℝ,
    ConvexOn ℝ unitClosedSquare u ∧
    ContinuousOn u unitClosedSquare ∧
    IsLipschitzOnSquare u ∧
    (∀ᵐ y ∂(volume.restrict (pentagonDomain r)), DifferentiableAt ℝ u y) ∧
    (∀ᵐ y ∂(volume.restrict (pentagonDomain r)), g y = toEuclid2 (grad2D u y))}

/-- Closed Hilbert **free convex-gradient cone** `K_r := closure (ch3FreeConvexGradConeLip r)` in `L^2(D_r; ℝ^2)`.
In `H^1(D_r)` convex Sobolev potentials, `K = {∇u : u ∈ H^1(D_r), u convex}` is closed by Poincaré +
weak stability of distributional convexity, so its `L^2` closure coincides with the true Ch. 3 cone `K`. -/
noncomputable def ch3FreeConvexGradCone (r : ℝ) : Set (Ch3PentagonL2 r) :=
  closure (ch3FreeConvexGradConeLip r)

/-- Clamped zero-trace convex-gradient subcone `C_r^{clamp} ⊆ K_r` of nonnegative convex Lipschitz
potentials `v ≥ 0` vanishing on the inner triangle `T_r = {y₁ + y₂ < r}` (strictly smaller than `K_r`). -/
def ch3ZeroTraceClampedGradCone (r : ℝ) : Set (Ch3PentagonL2 r) :=
  {g | ∃ v : ℝ × ℝ → ℝ,
    ConvexOn ℝ unitClosedSquare v ∧
    ContinuousOn v unitClosedSquare ∧
    IsLipschitzOnSquare v ∧
    (∀ y ∈ unitClosedSquare, 0 ≤ v y) ∧
    (∀ y ∈ swOpenTriangle r, v y = 0) ∧
    (∀ᵐ y ∂(volume.restrict (pentagonDomain r)), DifferentiableAt ℝ v y) ∧
    (∀ᵐ y ∂(volume.restrict (pentagonDomain r)), g y = toEuclid2 (grad2D v y))}

private lemma isLipschitzOnSquare_zero : IsLipschitzOnSquare (fun _ : ℝ × ℝ => (0 : ℝ)) :=
  ⟨0, le_rfl, fun _ _ _ _ => by simp⟩

private lemma isLipschitzOnSquare_smul {c : ℝ} (hc : 0 ≤ c) {v : ℝ × ℝ → ℝ}
    (hv : IsLipschitzOnSquare v) : IsLipschitzOnSquare (fun y => c * v y) := by
  rcases hv with ⟨L, hL, hLip⟩
  refine ⟨c * L, mul_nonneg hc hL, fun x hx y hy => ?_⟩
  rw [← mul_sub, abs_mul, abs_of_nonneg hc, mul_assoc]
  exact mul_le_mul_of_nonneg_left (hLip x hx y hy) hc

private lemma isLipschitzOnSquare_add {v₁ v₂ : ℝ × ℝ → ℝ}
    (hv₁ : IsLipschitzOnSquare v₁) (hv₂ : IsLipschitzOnSquare v₂) :
    IsLipschitzOnSquare (fun y => v₁ y + v₂ y) := by
  rcases hv₁ with ⟨L₁, hL₁, hLip₁⟩
  rcases hv₂ with ⟨L₂, hL₂, hLip₂⟩
  refine ⟨L₁ + L₂, add_nonneg hL₁ hL₂, fun x hx y hy => ?_⟩
  calc |v₁ x + v₂ x - (v₁ y + v₂ y)|
      = |(v₁ x - v₁ y) + (v₂ x - v₂ y)| := by ring_nf
    _ ≤ |v₁ x - v₁ y| + |v₂ x - v₂ y| := abs_add_le _ _
    _ ≤ L₁ * (|x.1 - y.1| + |x.2 - y.2|) + L₂ * (|x.1 - y.1| + |x.2 - y.2|) :=
        add_le_add (hLip₁ x hx y hy) (hLip₂ x hx y hy)
    _ = (L₁ + L₂) * (|x.1 - y.1| + |x.2 - y.2|) := by ring

theorem ch3FreeConvexGradConeLip_isConvexCone (r : ℝ) :
    IsConvexCone (ch3FreeConvexGradConeLip r) := by
  constructor
  · intro g₁ hg₁ g₂ hg₂ α β hα hβ _hαβ
    rcases hg₁ with ⟨v₁, hv₁Conv, hv₁Cont, hv₁Lip, hv₁Diff, hv₁Eq⟩
    rcases hg₂ with ⟨v₂, hv₂Conv, hv₂Cont, hv₂Lip, hv₂Diff, hv₂Eq⟩
    refine ⟨fun y => α * v₁ y + β * v₂ y, ?_, ?_, ?_, ?_, ?_⟩
    · exact (hv₁Conv.smul hα).add (hv₂Conv.smul hβ)
    · exact (continuousOn_const.mul hv₁Cont).add (continuousOn_const.mul hv₂Cont)
    · exact isLipschitzOnSquare_add (isLipschitzOnSquare_smul hα hv₁Lip) (isLipschitzOnSquare_smul hβ hv₂Lip)
    · filter_upwards [hv₁Diff, hv₂Diff] with y hy₁ hy₂
      exact (hy₁.const_mul α).add (hy₂.const_mul β)
    · have hAdd := MeasureTheory.Lp.coeFn_add (α • g₁) (β • g₂)
      have hSm1 := MeasureTheory.Lp.coeFn_smul α g₁
      have hSm2 := MeasureTheory.Lp.coeFn_smul β g₂
      filter_upwards [hAdd, hSm1, hSm2, hv₁Diff, hv₂Diff, hv₁Eq, hv₂Eq] with y hA hS1 hS2 hy₁ hy₂ he₁ he₂
      change (α • g₁ + β • g₂) y = _
      rw [hA, Pi.add_apply, hS1, hS2, Pi.smul_apply, Pi.smul_apply, he₁, he₂]
      have hfd : fderiv ℝ (fun w => α * v₁ w + β * v₂ w) y =
          α • fderiv ℝ v₁ y + β • fderiv ℝ v₂ y :=
        ((hy₁.hasFDerivAt.const_mul α).add (hy₂.hasFDerivAt.const_mul β)).fderiv
      have hg12 : grad2D (fun w => α * v₁ w + β * v₂ w) y =
          (α * (grad2D v₁ y).1 + β * (grad2D v₂ y).1,
           α * (grad2D v₁ y).2 + β * (grad2D v₂ y).2) := by
        ext <;> simp [grad2D, hfd, smul_eq_mul]
      ext i; fin_cases i <;> simp [toEuclid2, hg12, smul_eq_mul]
  · intro g hg t ht
    rcases hg with ⟨v, hvConv, hvCont, hvLip, hvDiff, hvEq⟩
    refine ⟨fun y => t * v y, hvConv.smul ht, continuousOn_const.mul hvCont,
      isLipschitzOnSquare_smul ht hvLip, ?_, ?_⟩
    · filter_upwards [hvDiff] with y hy
      exact hy.const_mul t
    · have hSm := MeasureTheory.Lp.coeFn_smul t g
      filter_upwards [hSm, hvDiff, hvEq] with y hS hy he
      change (t • g) y = _
      rw [hS, Pi.smul_apply, he]
      have hfd : fderiv ℝ (fun w => t * v w) y = t • fderiv ℝ v y := by
        have hfn : (fun w => t * v w) = t • v := rfl
        rw [hfn, fderiv_const_smul hy t]
      have hgt : grad2D (fun w => t * v w) y = (t * (grad2D v y).1, t * (grad2D v y).2) := by
        ext <;> simp [grad2D, hfd, smul_eq_mul]
      ext i; fin_cases i <;> simp [toEuclid2, hgt, smul_eq_mul]

theorem ch3FreeConvexGradCone_isClosed (r : ℝ) :
    IsClosed (ch3FreeConvexGradCone r) :=
  isClosed_closure

theorem ch3FreeConvexGradCone_isConvexCone (r : ℝ) :
    IsConvexCone (ch3FreeConvexGradCone r) := by
  have hCone := ch3FreeConvexGradConeLip_isConvexCone r
  refine ⟨hCone.1.closure, ?_⟩
  intro x hx t ht
  have hClosed : Continuous (fun z : Ch3PentagonL2 r => t • z) := continuous_const_smul t
  dsimp [ch3FreeConvexGradCone] at hx ⊢
  rw [mem_closure_iff_seq_limit] at hx
  obtain ⟨u, huMem, huLim⟩ := hx
  rw [mem_closure_iff_seq_limit]
  refine ⟨fun n => t • u n, fun n => hCone.2 (huMem n) ht, (hClosed.tendsto x).comp huLim⟩

theorem ch3FreeConvexGradConeLip_nonempty (r : ℝ) :
    (ch3FreeConvexGradConeLip r).Nonempty := by
  refine ⟨0, fun _ => 0, convexOn_const 0 ((convex_Icc _ _).prod (convex_Icc _ _)),
    continuousOn_const, isLipschitzOnSquare_zero,
    ae_of_all _ (fun _ => differentiableAt_const 0), ?_⟩
  have h0 := MeasureTheory.Lp.coeFn_zero (EuclideanSpace ℝ (Fin 2)) 2 (volume.restrict (pentagonDomain r))
  filter_upwards [h0] with y hy
  rw [hy]
  have hgd : grad2D (fun _ : ℝ × ℝ => (0 : ℝ)) y = (0, 0) := by
    ext <;> simp [grad2D]
  rw [hgd, toEuclid2_zero]; rfl

theorem ch3FreeConvexGradCone_nonempty (r : ℝ) :
    (ch3FreeConvexGradCone r).Nonempty :=
  (ch3FreeConvexGradConeLip_nonempty r).mono subset_closure

theorem ch3ZeroTraceClampedGradCone_isConvexCone (r : ℝ) :
    IsConvexCone (ch3ZeroTraceClampedGradCone r) := by
  constructor
  · intro g₁ hg₁ g₂ hg₂ α β hα hβ _hαβ
    rcases hg₁ with ⟨v₁, hv₁Conv, hv₁Cont, hv₁Lip, hv₁Nonneg, hv₁Zero, hv₁Diff, hv₁Eq⟩
    rcases hg₂ with ⟨v₂, hv₂Conv, hv₂Cont, hv₂Lip, hv₂Nonneg, hv₂Zero, hv₂Diff, hv₂Eq⟩
    refine ⟨fun y => α * v₁ y + β * v₂ y, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · exact (hv₁Conv.smul hα).add (hv₂Conv.smul hβ)
    · exact (continuousOn_const.mul hv₁Cont).add (continuousOn_const.mul hv₂Cont)
    · exact isLipschitzOnSquare_add (isLipschitzOnSquare_smul hα hv₁Lip) (isLipschitzOnSquare_smul hβ hv₂Lip)
    · intro y hy
      exact add_nonneg (mul_nonneg hα (hv₁Nonneg y hy)) (mul_nonneg hβ (hv₂Nonneg y hy))
    · intro y hy
      dsimp
      rw [hv₁Zero y hy, hv₂Zero y hy]; ring
    · filter_upwards [hv₁Diff, hv₂Diff] with y hy₁ hy₂
      exact (hy₁.const_mul α).add (hy₂.const_mul β)
    · have hAdd := MeasureTheory.Lp.coeFn_add (α • g₁) (β • g₂)
      have hSm1 := MeasureTheory.Lp.coeFn_smul α g₁
      have hSm2 := MeasureTheory.Lp.coeFn_smul β g₂
      filter_upwards [hAdd, hSm1, hSm2, hv₁Diff, hv₂Diff, hv₁Eq, hv₂Eq] with y hA hS1 hS2 hy₁ hy₂ he₁ he₂
      change (α • g₁ + β • g₂) y = _
      rw [hA, Pi.add_apply, hS1, hS2, Pi.smul_apply, Pi.smul_apply, he₁, he₂]
      have hfd : fderiv ℝ (fun w => α * v₁ w + β * v₂ w) y =
          α • fderiv ℝ v₁ y + β • fderiv ℝ v₂ y :=
        ((hy₁.hasFDerivAt.const_mul α).add (hy₂.hasFDerivAt.const_mul β)).fderiv
      have hg12 : grad2D (fun w => α * v₁ w + β * v₂ w) y =
          (α * (grad2D v₁ y).1 + β * (grad2D v₂ y).1,
           α * (grad2D v₁ y).2 + β * (grad2D v₂ y).2) := by
        ext <;> simp [grad2D, hfd, smul_eq_mul]
      ext i; fin_cases i <;> simp [toEuclid2, hg12, smul_eq_mul]
  · intro g hg t ht
    rcases hg with ⟨v, hvConv, hvCont, hvLip, hvNonneg, hvZero, hvDiff, hvEq⟩
    refine ⟨fun y => t * v y, hvConv.smul ht, continuousOn_const.mul hvCont,
      isLipschitzOnSquare_smul ht hvLip, fun y hy => mul_nonneg ht (hvNonneg y hy),
      fun y hy => by dsimp; rw [hvZero y hy, mul_zero], ?_, ?_⟩
    · filter_upwards [hvDiff] with y hy
      exact hy.const_mul t
    · have hSm := MeasureTheory.Lp.coeFn_smul t g
      filter_upwards [hSm, hvDiff, hvEq] with y hS hy he
      change (t • g) y = _
      rw [hS, Pi.smul_apply, he]
      have hfd : fderiv ℝ (fun w => t * v w) y = t • fderiv ℝ v y := by
        have hfn : (fun w => t * v w) = t • v := rfl
        rw [hfn, fderiv_const_smul hy t]
      have hgt : grad2D (fun w => t * v w) y = (t * (grad2D v y).1, t * (grad2D v y).2) := by
        ext <;> simp [grad2D, hfd, smul_eq_mul]
      ext i; fin_cases i <;> simp [toEuclid2, hgt, smul_eq_mul]

/-- Inclusion `C_r^{clamp} ⊆ ch3FreeConvexGradConeLip r ⊆ ch3FreeConvexGradCone r` and polar inclusion. -/
theorem ch3ZeroTraceClampedGradCone_subset_free (r : ℝ) :
    ch3ZeroTraceClampedGradCone r ⊆ ch3FreeConvexGradConeLip r ∧
    ch3FreeConvexGradConeLip r ⊆ ch3FreeConvexGradCone r ∧
    polarCone (ch3FreeConvexGradCone r) ⊆ polarCone (ch3ZeroTraceClampedGradCone r) := by
  have h1 : ch3ZeroTraceClampedGradCone r ⊆ ch3FreeConvexGradConeLip r := by
    rintro g ⟨v, h1, h2, h3, _, _, h6, h7⟩
    exact ⟨v, h1, h2, h3, h6, h7⟩
  have h2 : ch3FreeConvexGradConeLip r ⊆ ch3FreeConvexGradCone r := subset_closure
  refine ⟨h1, h2, fun ξ hξ q hq => hξ q (h2 (h1 hq))⟩

/-- **Hilbert Projection Existence & Uniqueness** for any nonempty closed convex subset `K` of a Hilbert space
(proved directly via parallelogram law + completeness, instantiated to `ch3FreeConvexGradCone r`). -/
theorem exists_unique_isConeProjection_of_isClosed_convex
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    {K : Set E} (hClosed : IsClosed K) (hConv : Convex ℝ K) (hNe : K.Nonempty) (f : E) :
    ∃! p : E, IsConeProjection K f p := by
  let S := {t : ℝ | ∃ q ∈ K, t = ‖f - q‖}
  have hS_ne : S.Nonempty := let ⟨q₀, hq₀⟩ := hNe; ⟨‖f - q₀‖, q₀, hq₀, rfl⟩
  have hS_bdd : BddBelow S := ⟨0, by rintro _ ⟨q, _, rfl⟩; exact norm_nonneg _⟩
  let d := sInf S
  have hChoose : ∀ n : ℕ, ∃ q ∈ K, ‖f - q‖ < d + 1 / ((n : ℝ) + 1) := by
    intro n
    have hlt : d < d + 1 / ((n : ℝ) + 1) := lt_add_of_pos_right d (by positivity)
    obtain ⟨t, ⟨q, hqK, rfl⟩, ht⟩ := exists_lt_of_csInf_lt hS_ne hlt
    exact ⟨q, hqK, ht⟩
  choose q hqK hqDist using hChoose
  have hCauchy : CauchySeq q := by
    rw [Metric.cauchySeq_iff]
    intro ε hε
    obtain ⟨N, hN⟩ := exists_nat_gt (8 * (d + 1) / (ε ^ 2))
    refine ⟨N, fun m hm n hn => ?_⟩
    have hMidMem : (1 / 2 : ℝ) • q m + (1 / 2 : ℝ) • q n ∈ K :=
      hConv (hqK m) (hqK n) (by norm_num) (by norm_num) (by norm_num)
    have hdMid : d ≤ ‖f - ((1 / 2 : ℝ) • q m + (1 / 2 : ℝ) • q n)‖ :=
      csInf_le hS_bdd ⟨_, hMidMem, rfl⟩
    have hMid2 : 2 * d ≤ ‖(f - q m) + (f - q n)‖ := by
      have hEq : f - ((1 / 2 : ℝ) • q m + (1 / 2 : ℝ) • q n) = (1 / 2 : ℝ) • ((f - q m) + (f - q n)) := by
        rw [smul_add, smul_sub, smul_sub]
        have hf : (1 / 2 : ℝ) • f + (1 / 2 : ℝ) • f = f := by
          rw [← add_smul]
          norm_num
        nth_rw 1 [← hf]
        abel
      rw [hEq, norm_smul, Real.norm_of_nonneg (by norm_num)] at hdMid
      linarith
    have hPar := parallelogram_law_with_norm ℝ (f - q m) (f - q n)
    have hSub : (f - q m) - (f - q n) = -(q m - q n) := by abel
    rw [hSub, norm_neg] at hPar
    have hmSq : ‖f - q m‖ ^ 2 < d ^ 2 + (2 * d + 1) / ((m : ℝ) + 1) := by
      let em : ℝ := 1 / ((m : ℝ) + 1)
      have h1 : ‖f - q m‖ < d + em := hqDist m
      have h2 : ‖f - q m‖ ^ 2 < (d + em) ^ 2 :=
        pow_lt_pow_left₀ h1 (norm_nonneg _) (by decide : 2 ≠ 0)
      have hem0 : 0 ≤ em := by dsimp [em]; positivity
      have hem1 : em ≤ 1 := div_le_one_of_le₀ (by linarith) (by positivity)
      have h3 : em ^ 2 ≤ em := by nlinarith
      rw [← mul_one_div]
      change ‖f - q m‖ ^ 2 < d ^ 2 + (2 * d + 1) * em
      nlinarith only [h2, h3]
    have hnSq : ‖f - q n‖ ^ 2 < d ^ 2 + (2 * d + 1) / ((n : ℝ) + 1) := by
      let en : ℝ := 1 / ((n : ℝ) + 1)
      have h1 : ‖f - q n‖ < d + en := hqDist n
      have h2 : ‖f - q n‖ ^ 2 < (d + en) ^ 2 :=
        pow_lt_pow_left₀ h1 (norm_nonneg _) (by decide : 2 ≠ 0)
      have hen0 : 0 ≤ en := by dsimp [en]; positivity
      have hen1 : en ≤ 1 := div_le_one_of_le₀ (by linarith) (by positivity)
      have h3 : en ^ 2 ≤ en := by nlinarith
      rw [← mul_one_div]
      change ‖f - q n‖ ^ 2 < d ^ 2 + (2 * d + 1) * en
      nlinarith only [h2, h3]
    have hN0 : (0 : ℝ) < (N : ℝ) + 1 := by positivity
    let eN : ℝ := 1 / ((N : ℝ) + 1)
    have hBoundM : 1 / ((m : ℝ) + 1) ≤ eN :=
      one_div_le_one_div_of_le hN0 (by exact_mod_cast Nat.add_le_add_right hm 1)
    have hBoundN : 1 / ((n : ℝ) + 1) ≤ eN :=
      one_div_le_one_div_of_le hN0 (by exact_mod_cast Nat.add_le_add_right hn 1)
    have hdNonneg : 0 ≤ d := le_csInf hS_ne (by rintro _ ⟨q', _, rfl⟩; exact norm_nonneg _)
    have hSqMid : 4 * d ^ 2 ≤ ‖(f - q m) + (f - q n)‖ ^ 2 := by
      have h := pow_le_pow_left₀ (by linarith) hMid2 2
      linarith
    have hQ : ‖q m - q n‖ ^ 2 < ε ^ 2 := by
      have h4 : ‖q m - q n‖ ^ 2 ≤ 2 * (‖f - q m‖ ^ 2 + ‖f - q n‖ ^ 2) - 4 * d ^ 2 := by linarith
      have h2d1 : 0 ≤ 2 * d + 1 := by linarith
      have hm' : ‖f - q m‖ ^ 2 < d ^ 2 + (2 * d + 1) * eN := by
        have hm0 : ‖f - q m‖ ^ 2 < d ^ 2 + (2 * d + 1) * (1 / ((m : ℝ) + 1)) := by
          simpa [div_eq_mul_inv] using hmSq
        nlinarith
      have hn' : ‖f - q n‖ ^ 2 < d ^ 2 + (2 * d + 1) * eN := by
        have hn0 : ‖f - q n‖ ^ 2 < d ^ 2 + (2 * d + 1) * (1 / ((n : ℝ) + 1)) := by
          simpa [div_eq_mul_inv] using hnSq
        nlinarith
      have h5 : 2 * (‖f - q m‖ ^ 2 + ‖f - q n‖ ^ 2) - 4 * d ^ 2 < 4 * (2 * d + 1) * eN := by linarith
      have h6 : 4 * (2 * d + 1) * eN ≤ 8 * (d + 1) * eN := by
        have : 0 ≤ eN := by dsimp [eN]; positivity
        nlinarith
      have h7 : 8 * (d + 1) * eN < ε ^ 2 := by
        dsimp [eN]
        rw [mul_one_div, div_lt_iff₀ hN0]
        have hN' : 8 * (d + 1) / (ε ^ 2) < (N : ℝ) + 1 := by linarith
        rw [div_lt_iff₀ (sq_pos_of_pos hε)] at hN'
        linarith
      linarith
    rw [dist_eq_norm]
    exact (sq_lt_sq₀ (norm_nonneg _) hε.le).mp hQ
  obtain ⟨p, hpLim⟩ := cauchySeq_tendsto_of_complete hCauchy
  have hpMem : p ∈ K := hClosed.mem_of_tendsto hpLim (Eventually.of_forall hqK)
  have hpDist : ‖f - p‖ = d := by
    have hGe : d ≤ ‖f - p‖ := csInf_le hS_bdd ⟨p, hpMem, rfl⟩
    have hLimNorm : Tendsto (fun n => ‖f - q n‖) atTop (nhds ‖f - p‖) :=
      (continuous_const.sub continuous_id).norm.tendsto p |>.comp hpLim
    have hLe : ‖f - p‖ ≤ d := by
      refine le_of_forall_pos_le_add fun ε hε => ?_
      obtain ⟨N, hN⟩ := exists_nat_gt (1 / ε)
      have hEv : ∀ᶠ n in atTop, ‖f - q n‖ ≤ d + ε := by
        refine eventually_atTop.mpr ⟨N, fun n hn => ?_⟩
        have hNpos : (0 : ℝ) < (N : ℝ) + 1 := by positivity
        have h1 : 1 / ((n : ℝ) + 1) ≤ 1 / ((N : ℝ) + 1) :=
          one_div_le_one_div_of_le hNpos (by exact_mod_cast Nat.add_le_add_right hn 1)
        have h2 : 1 / ((N : ℝ) + 1) < ε := by
          rw [div_lt_iff₀ hNpos]
          have hN' : 1 / ε < (N : ℝ) + 1 := by linarith
          rw [div_lt_iff₀ hε] at hN'
          linarith
        linarith [hqDist n]
      exact le_of_tendsto hLimNorm hEv
    exact le_antisymm hLe hGe
  have hVar : ∀ y ∈ K, inner ℝ (f - p) (y - p) ≤ 0 := by
    intro y hy
    by_contra! hPos
    let D := ‖y - p‖ ^ 2 + 1
    have hDpos : 0 < D := by positivity
    let t := min (1 : ℝ) (inner ℝ (f - p) (y - p) / D)
    have htPos : 0 < t := lt_min zero_lt_one (div_pos hPos hDpos)
    have htLe1 : t ≤ 1 := min_le_left _ _
    have hMem : (1 - t) • p + t • y ∈ K := hConv hpMem hy (sub_nonneg.mpr htLe1) htPos.le (by ring)
    have hNormLe : ‖f - p‖ ^ 2 ≤ ‖f - ((1 - t) • p + t • y)‖ ^ 2 := by
      have h0 : ‖f - p‖ ≤ ‖f - ((1 - t) • p + t • y)‖ :=
        hpDist.symm ▸ csInf_le hS_bdd ⟨_, hMem, rfl⟩
      exact pow_le_pow_left₀ (norm_nonneg _) h0 2
    have hEq : f - ((1 - t) • p + t • y) = (f - p) - t • (y - p) := by
      rw [smul_sub, sub_smul, one_smul]; abel
    rw [hEq, norm_sub_sq_real (f - p) (t • (y - p)), norm_smul, Real.norm_of_nonneg htPos.le,
      real_inner_smul_right] at hNormLe
    have hIneq2 : 2 * inner ℝ (f - p) (y - p) ≤ t * ‖y - p‖ ^ 2 := by
      have hIneq : 2 * t * inner ℝ (f - p) (y - p) ≤ t ^ 2 * ‖y - p‖ ^ 2 := by linarith
      apply le_of_mul_le_mul_left _ htPos
      nlinarith only [hIneq]
    have htLe2 : t ≤ inner ℝ (f - p) (y - p) / D := min_le_right _ _
    have hBound : t * ‖y - p‖ ^ 2 ≤ inner ℝ (f - p) (y - p) * (‖y - p‖ ^ 2 / D) := by
      calc t * ‖y - p‖ ^ 2 ≤ (inner ℝ (f - p) (y - p) / D) * ‖y - p‖ ^ 2 :=
            mul_le_mul_of_nonneg_right htLe2 (sq_nonneg _)
        _ = inner ℝ (f - p) (y - p) * (‖y - p‖ ^ 2 / D) := by ring
    have hRatio : ‖y - p‖ ^ 2 / D < 1 := (div_lt_one hDpos).mpr (by dsimp [D]; linarith)
    have hStrict : inner ℝ (f - p) (y - p) * (‖y - p‖ ^ 2 / D) < inner ℝ (f - p) (y - p) :=
      mul_lt_of_lt_one_right hPos hRatio
    linarith
  refine ⟨p, ⟨hpMem, hVar⟩, fun p' hp' => ?_⟩
  have h1 : inner ℝ (f - p) (p' - p) ≤ 0 := hVar p' hp'.1
  have h2 : inner ℝ (f - p') (p - p') ≤ 0 := hp'.2 p hpMem
  have hAdd : inner ℝ (p' - p) (p' - p) ≤ 0 := by
    have hEq : (f - p) - (f - p') = p' - p := by abel
    calc inner ℝ (p' - p) (p' - p)
        = inner ℝ ((f - p) - (f - p')) (p' - p) := by rw [hEq]
      _ = inner ℝ (f - p) (p' - p) - inner ℝ (f - p') (p' - p) := inner_sub_left _ _ _
      _ = inner ℝ (f - p) (p' - p) + inner ℝ (f - p') (p - p') := by
          simp only [show p' - p = -(p - p') by abel, inner_neg_right]
          ring
      _ ≤ 0 := add_nonpos h1 h2
  rw [real_inner_self_eq_norm_sq] at hAdd
  have hNorm0 : ‖p' - p‖ = 0 := by nlinarith [norm_nonneg (p' - p)]
  exact sub_eq_zero.mp (norm_eq_zero.mp hNorm0)

theorem exists_unique_isConeProjection_ch3FreeConvexGradCone (r : ℝ) (f : Ch3PentagonL2 r) :
    ∃! p : Ch3PentagonL2 r, IsConeProjection (ch3FreeConvexGradCone r) f p :=
  exists_unique_isConeProjection_of_isClosed_convex
    (ch3FreeConvexGradCone_isClosed r)
    (ch3FreeConvexGradCone_isConvexCone r).1
    (ch3FreeConvexGradCone_nonempty r) f

/-!
## 2. Geometry & Separation: `C_r^{clamp}` vs `K_r` and Volume of `D_r`
-/

lemma isMeasurable_pentagonDomain (r : ℝ) : MeasurableSet (pentagonDomain r) := by
  have h1 : IsOpen (pentagonDomain r) :=
    (isOpen_Ioo.prod isOpen_Ioo).inter (isOpen_lt continuous_const (continuous_fst.add continuous_snd))
  exact h1.measurableSet

lemma pentagonDomain_eq_swOpenExterior (r : ℝ) :
    pentagonDomain r = swOpenExterior r := rfl

lemma isFiniteMeasure_pentagonDomain (r : ℝ) :
    IsFiniteMeasure (volume.restrict (pentagonDomain r)) := by
  refine ⟨?_⟩
  rw [Measure.restrict_apply_univ]
  have hSub : pentagonDomain r ⊆ unitClosedSquare := fun _ hy =>
    ⟨⟨hy.1.1.1.le, hy.1.1.2.le⟩, ⟨hy.1.2.1.le, hy.1.2.2.le⟩⟩
  have hSq : volume unitClosedSquare < ⊤ := by
    have hEq : unitClosedSquare = Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (0 : ℝ) 1 := rfl
    rw [hEq, Measure.volume_eq_prod, Measure.prod_prod]
    simp [Real.volume_Icc]
  exact lt_of_le_of_lt (measure_mono hSub) hSq

theorem volume_pentagonDomain (r : ℝ) (hr0 : 0 ≤ r) (hr1 : r ≤ 1) :
    volume (pentagonDomain r) = ENNReal.ofReal (1 - r ^ 2 / 2) ∧
    (volume (pentagonDomain r)).toReal = 1 - r ^ 2 / 2 := by
  have hChord : volume (swChord r) = 0 := by
    have hsum : Continuous coordSum := continuous_fst.add continuous_snd
    have hline : volume {y : ℝ × ℝ | coordSum y = r} = 0 := by
      change (volume.prod volume) {y : ℝ × ℝ | coordSum y = r} = 0
      rw [Measure.prod_apply (isClosed_eq hsum continuous_const).measurableSet]
      have hsection (x : ℝ) :
          Prod.mk x ⁻¹' {y : ℝ × ℝ | coordSum y = r} = {r - x} := by
        ext z
        change (x + z = r) ↔ z = r - x
        constructor <;> intro hz <;> linarith
      simp only [hsection, measure_singleton, lintegral_zero]
    exact measure_mono_null (fun _ hy => hy.2) hline
  have hMeasT : MeasurableSet (swOpenTriangle r) :=
    ((isOpen_Ioo.prod isOpen_Ioo).inter
      (isOpen_lt (continuous_fst.add continuous_snd) continuous_const)).measurableSet
  have htri : volume (swOpenTriangle r) = ENNReal.ofReal (r ^ 2 / 2) := by
    change (volume.prod volume) (swOpenTriangle r) = _
    rw [Measure.prod_apply hMeasT]
    have hsection (x : ℝ) : volume (Prod.mk x ⁻¹' swOpenTriangle r) =
        (Set.Ioo 0 r).indicator (fun x => ENNReal.ofReal (r - x)) x := by
      by_cases hx : x ∈ Set.Ioo (0 : ℝ) r
      · rw [Set.indicator_of_mem hx]
        have he : Prod.mk x ⁻¹' swOpenTriangle r = Set.Ioo 0 (r - x) := by
          ext z
          change ((0 < x ∧ x < 1) ∧ (0 < z ∧ z < 1)) ∧ x + z < r ↔ 0 < z ∧ z < r - x
          constructor
          · rintro ⟨⟨_, hz⟩, hc⟩
            exact ⟨hz.1, by linarith⟩
          · intro hz
            exact ⟨⟨⟨hx.1, hx.2.trans_le hr1⟩, ⟨hz.1, by linarith [hx.1, hz.2]⟩⟩,
              by linarith [hz.2]⟩
        rw [he, Real.volume_Ioo, sub_zero]
      · rw [Set.indicator_of_notMem hx]
        have he : Prod.mk x ⁻¹' swOpenTriangle r = ∅ := by
          apply Set.eq_empty_iff_forall_notMem.mpr
          intro z hz
          change ((0 < x ∧ x < 1) ∧ (0 < z ∧ z < 1)) ∧ x + z < r at hz
          exact hx ⟨hz.1.1.1, by linarith [hz.1.2.1, hz.2]⟩
        simp [he]
    simp only [hsection]
    rw [lintegral_indicator measurableSet_Ioo]
    have hi : IntegrableOn (fun x : ℝ => r - x) (Set.Ioo 0 r) :=
      (continuous_const.sub continuous_id).continuousOn.integrableOn_Icc.mono_set
        Set.Ioo_subset_Icc_self
    rw [← ofReal_integral_eq_lintegral_ofReal hi]
    · congr 1
      rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le hr0]
      have hd (x : ℝ) : HasDerivAt (fun t : ℝ => r * t - t ^ 2 / 2) (r - x) x := by
        convert ((hasDerivAt_id x).const_mul r).sub
          ((hasDerivAt_id x).pow 2 |>.div_const 2) using 1
        · rfl
        · simp [id_eq]
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ => hd x)
        ((continuous_const (y := r)).sub continuous_id |>.intervalIntegrable 0 r)]
      ring
    · filter_upwards [ae_restrict_mem measurableSet_Ioo] with x hx
      exact sub_nonneg.mpr hx.2.le
  have hDisj : Disjoint (swOpenTriangle r) (pentagonDomain r) :=
    Set.disjoint_left.mpr fun _ hy1 hy2 => lt_asymm hy1.2 hy2.2
  have hAe : (swOpenTriangle r ∪ pentagonDomain r : Set (ℝ × ℝ)) =ᵐ[volume] unitOpenSquare := by
    have h0 : ∀ᵐ y ∂(volume : Measure (ℝ × ℝ)), y ∉ swChord r :=
      ae_iff.mpr (by simpa using hChord)
    filter_upwards [h0] with y hy
    refine ⟨fun h => h.elim And.left And.left, fun h => ?_⟩
    have hc : y ∈ unitClosedSquare := ⟨⟨h.1.1.le, h.1.2.le⟩, ⟨h.2.1.le, h.2.2.le⟩⟩
    exact (lt_or_gt_of_ne (fun heq => hy ⟨hc, heq⟩)).elim (fun hlt => Or.inl ⟨h, hlt⟩)
      (fun hgt => Or.inr ⟨h, hgt⟩)
  have hUnit : volume unitOpenSquare = (1 : ENNReal) := by
    have hEq : unitOpenSquare = Set.Ioo (0 : ℝ) 1 ×ˢ Set.Ioo (0 : ℝ) 1 := rfl
    rw [hEq, Measure.volume_eq_prod, Measure.prod_prod]
    simp [Real.volume_Ioo]
  have hMeasP : MeasurableSet (pentagonDomain r) := isMeasurable_pentagonDomain r
  have hSum : volume (swOpenTriangle r) + volume (pentagonDomain r) = 1 := by
    rw [← measure_union hDisj hMeasP, measure_congr hAe, hUnit]
  have hrSq : r ^ 2 / 2 ≤ 1 := by nlinarith
  have hSub : volume (pentagonDomain r) = ENNReal.ofReal (1 - r ^ 2 / 2) := by
    have hTriFin : volume (swOpenTriangle r) ≠ ⊤ := by rw [htri]; simp
    have hEq' : volume (pentagonDomain r) = 1 - volume (swOpenTriangle r) :=
      by
        rw [← hSum, ENNReal.add_sub_cancel_left hTriFin]
    rw [hEq', htri, ← ENNReal.ofReal_one, ← ENNReal.ofReal_sub _ (by positivity)]
  refine ⟨hSub, ?_⟩
  rw [hSub, ENNReal.toReal_ofReal (by linarith)]

private lemma memLp_of_bounded_aeMeasurable {r : ℝ} {C : ℝ} (_hC : 0 ≤ C)
    {φ : ℝ × ℝ → EuclideanSpace ℝ (Fin 2)}
    (hMeas : AEStronglyMeasurable φ (volume.restrict (pentagonDomain r)))
    (hBdd : ∀ᵐ y ∂(volume.restrict (pentagonDomain r)), ‖φ y‖ ≤ C) :
    MemLp φ 2 (volume.restrict (pentagonDomain r)) := by
  have : IsFiniteMeasure (volume.restrict (pentagonDomain r)) := isFiniteMeasure_pentagonDomain r
  have hTop : MemLp φ ⊤ (volume.restrict (pentagonDomain r)) :=
    memLp_top_of_bound hMeas C hBdd
  exact hTop.mono_exponent (by norm_num)

/-- Strict separation of the free convex-gradient cone `K_r` from the clamped zero-trace subcone `C_r^{clamp}`
(and even its `L^2` closure), together with strict separation of their polar cones, via Hahn–Banach witness
`ψ(y) = (y₁ - r/3, y₂ - r/3)` and `gNeg = (-1, -1)`. -/
theorem ch3_negCoordSum_mem_free_not_clamped (r : ℝ) (hr0 : 0 < r) (hr1 : r < 1) :
    ∃ (gNeg ξSep : Ch3PentagonL2 r),
      gNeg ∈ ch3FreeConvexGradCone r ∧
      gNeg ∉ closure (ch3ZeroTraceClampedGradCone r) ∧
      gNeg ∉ ch3ZeroTraceClampedGradCone r ∧
      ξSep ∈ polarCone (ch3ZeroTraceClampedGradCone r) ∧
      ξSep ∉ polarCone (ch3FreeConvexGradCone r) := by
  let p : ℝ × ℝ := (r / 3, r / 3)
  have hpTri : p ∈ swOpenTriangle r := by
    change ((0 < r / 3 ∧ r / 3 < 1) ∧ (0 < r / 3 ∧ r / 3 < 1)) ∧
      r / 3 + r / 3 < r
    exact ⟨⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩, by linarith⟩
  have hpSq : p ∈ unitClosedSquare :=
    ⟨⟨hpTri.1.1.1.le, hpTri.1.1.2.le⟩, ⟨hpTri.1.2.1.le, hpTri.1.2.2.le⟩⟩
  let gFun : ℝ × ℝ → EuclideanSpace ℝ (Fin 2) := fun _ => toEuclid2 (-1, -1)
  have hgMemLp : MemLp gFun 2 (volume.restrict (pentagonDomain r)) :=
    memLp_of_bounded_aeMeasurable (norm_nonneg (toEuclid2 (-1, -1)))
      aestronglyMeasurable_const (ae_of_all _ fun _ => le_rfl)
  let gNeg : Ch3PentagonL2 r := hgMemLp.toLp gFun
  have hContToEuclid : Continuous toEuclid2 := by
    have hEq : toEuclid2 = fun p : ℝ × ℝ => p.1 • toEuclid2 (1, 0) + p.2 • toEuclid2 (0, 1) := by
      ext p i; fin_cases i <;> simp [toEuclid2]
    rw [hEq]
    exact (continuous_fst.smul continuous_const).add (continuous_snd.smul continuous_const)
  let sepFun : ℝ × ℝ → EuclideanSpace ℝ (Fin 2) := fun y => toEuclid2 (-(y.1 - r / 3), -(y.2 - r / 3))
  have hSepMeas : AEStronglyMeasurable sepFun (volume.restrict (pentagonDomain r)) :=
    (hContToEuclid.comp (((continuous_fst.sub continuous_const).neg).prodMk
      ((continuous_snd.sub continuous_const).neg))).aestronglyMeasurable
  have hSepBdd : ∀ᵐ y ∂(volume.restrict (pentagonDomain r)), ‖sepFun y‖ ≤ 4 := by
    filter_upwards [ae_restrict_mem (isMeasurable_pentagonDomain r)] with y hy
    have hy1 : |-(y.1 - r / 3)| ≤ 2 := by
      have := hy.1.1.1; have := hy.1.1.2
      rw [abs_le]; constructor <;> linarith
    have hy2 : |-(y.2 - r / 3)| ≤ 2 := by
      have := hy.1.2.1; have := hy.1.2.2
      rw [abs_le]; constructor <;> linarith
    have hns : ‖sepFun y‖ ^ 2 ≤ 4 ^ 2 := by
      dsimp [sepFun]
      rw [toEuclid2_norm_sq]
      nlinarith [abs_le.mp hy1, abs_le.mp hy2]
    exact (sq_le_sq₀ (norm_nonneg _) (by norm_num)).mp hns
  let ξSep : Ch3PentagonL2 r := (memLp_of_bounded_aeMeasurable (by norm_num) hSepMeas hSepBdd).toLp sepFun
  have hgFree : gNeg ∈ ch3FreeConvexGradCone r := by
    apply subset_closure
    let uNeg : ℝ × ℝ → ℝ := fun y => -(y.1 + y.2)
    have hConv : ConvexOn ℝ unitClosedSquare uNeg := by
      refine ⟨(convex_Icc _ _).prod (convex_Icc _ _), fun x _ y _ a b _ _ _ => ?_⟩
      change -(a * x.1 + b * y.1 + (a * x.2 + b * y.2)) ≤
        a * (-(x.1 + x.2)) + b * (-(y.1 + y.2))
      linarith
    have hCont : ContinuousOn uNeg unitClosedSquare :=
      ((continuous_fst.add continuous_snd).neg).continuousOn
    have hLip : IsLipschitzOnSquare uNeg := by
      refine ⟨1, zero_le_one, fun x _ y _ => ?_⟩
      dsimp [uNeg]
      rw [one_mul, show -(x.1 + x.2) - -(y.1 + y.2) = (y.1 - x.1) + (y.2 - x.2) by ring]
      exact (abs_add_le _ _).trans (by rw [abs_sub_comm x.1 y.1, abs_sub_comm x.2 y.2])
    have hDiff : ∀ y : ℝ × ℝ, DifferentiableAt ℝ uNeg y := fun y =>
      (differentiableAt_fst.add differentiableAt_snd).neg
    refine ⟨uNeg, hConv, hCont, hLip, ae_of_all _ hDiff, ?_⟩
    have hCoe := (hgMemLp.coeFn_toLp (f := gFun))
    filter_upwards [hCoe] with y hy
    change gNeg y = _
    rw [hy]
    have hfd : fderiv ℝ uNeg y = -(ContinuousLinearMap.fst ℝ ℝ ℝ + ContinuousLinearMap.snd ℝ ℝ ℝ) :=
      ((ContinuousLinearMap.fst ℝ ℝ ℝ + ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt.neg).fderiv
    have hgd : grad2D uNeg y = (-1, -1) := by
      ext <;> simp [grad2D, hfd]
    rw [hgd]
  have hSepNonposClamp : ∀ q ∈ closure (ch3ZeroTraceClampedGradCone r), inner ℝ ξSep q ≤ 0 := by
    have hSepNonposLip : ∀ q ∈ ch3ZeroTraceClampedGradCone r, inner ℝ ξSep q ≤ 0 := by
      rintro q ⟨v, hvConv, _, _, hvNonneg, hvZero, hvDiff, hvEq⟩
      rw [MeasureTheory.L2.inner_def]
      refine integral_nonpos_of_ae ?_
      have hCoeSep := MemLp.coeFn_toLp (memLp_of_bounded_aeMeasurable (by norm_num) hSepMeas hSepBdd)
      filter_upwards [ae_restrict_mem (isMeasurable_pentagonDomain r), hCoeSep, hvDiff, hvEq]
        with y hyD hSy hyDiff hqy
      rw [hSy, hqy]
      change inner ℝ (sepFun y) (toEuclid2 (grad2D v y)) ≤ 0
      dsimp [sepFun]
      rw [toEuclid2_inner]
      have hySq : y ∈ unitClosedSquare := ⟨⟨hyD.1.1.1.le, hyD.1.1.2.le⟩, ⟨hyD.1.2.1.le, hyD.1.2.2.le⟩⟩
      let γ : ℝ → ℝ × ℝ := fun t => (1 - t) • y + t • p
      have hDeriv0 : HasDerivAt (fun t => v (γ t)) (fderiv ℝ v y (p - y)) 0 := by
        have hγ : HasDerivAt γ (p - y) 0 := by
          have h1 : HasDerivAt (fun t : ℝ => (1 - t) • y) ((-1 : ℝ) • y) 0 :=
            ((hasDerivAt_id (0 : ℝ)).const_sub 1).smul_const y
          have h2 : HasDerivAt (fun t : ℝ => t • p) ((1 : ℝ) • p) 0 :=
            (hasDerivAt_id 0).smul_const p
          have hAdd := h1.add h2
          convert hAdd using 1
          · simp [one_smul, neg_smul, sub_eq_add_neg]; abel
        have hγ0 : γ 0 = y := by simp [γ]
        exact hyDiff.hasFDerivAt.comp_hasDerivAt_of_eq (0 : ℝ) hγ hγ0.symm
      have hQuotLe : ∀ t ∈ Set.Ioo (0 : ℝ) 1, (v (γ t) - v (γ 0)) / t ≤ 0 := by
        intro t ht
        have hγt : γ t ∈ unitClosedSquare :=
          ((convex_Icc _ _).prod (convex_Icc _ _)) hySq hpSq (sub_nonneg.mpr ht.2.le) ht.1.le (by ring)
        have hConvIneq : v (γ t) ≤ (1 - t) * v y + t * v p := hvConv.2 hySq hpSq (sub_nonneg.mpr ht.2.le) ht.1.le (by ring)
        rw [hvZero p hpTri, mul_zero, add_zero] at hConvIneq
        have hγ0 : v (γ 0) = v y := by simp [γ]
        rw [hγ0]
        refine div_nonpos_of_nonpos_of_nonneg ?_ ht.1.le
        nlinarith [hvNonneg y hySq, ht.1]
      have hTend : Tendsto (fun t => (v (γ t) - v (γ 0)) / t) (nhdsWithin 0 (Set.Ioo 0 1))
          (nhds (fderiv ℝ v y (p - y))) := by
        have hSlope := hDeriv0.tendsto_slope_zero
        have hSubIoo : nhdsWithin (0 : ℝ) (Set.Ioo 0 1) ≤ nhdsWithin 0 ({0}ᶜ) :=
          nhdsWithin_mono 0 (fun t ht h0 => by subst h0; exact (lt_irrefl 0) ht.1)
        exact (hSlope.mono_left hSubIoo).congr' (Eventually.of_forall fun t => by simp [smul_eq_mul, div_eq_mul_inv, mul_comm])
      have : (nhdsWithin (0 : ℝ) (Set.Ioo 0 1)).NeBot :=
        mem_closure_iff_nhdsWithin_neBot.mp (by rw [closure_Ioo (by norm_num : (0 : ℝ) ≠ 1)]; exact ⟨le_rfl, zero_le_one⟩)
      have hFderivLe : fderiv ℝ v y (p - y) ≤ 0 :=
        le_of_tendsto hTend (eventually_nhdsWithin_of_forall fun t ht => hQuotLe t ht)
      have hFderivEq : fderiv ℝ v y (p - y) =
          (-(y.1 - r / 3)) * (grad2D v y).1 + (-(y.2 - r / 3)) * (grad2D v y).2 := by
        have hp_eq : p - y = (p.1 - y.1) • ((1 : ℝ), (0 : ℝ)) + (p.2 - y.2) • ((0 : ℝ), (1 : ℝ)) := by
          ext <;> simp [p]
        rw [hp_eq, map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]
        dsimp [grad2D, p]; ring
      linarith
    have hContInn : Continuous (fun q : Ch3PentagonL2 r => inner ℝ ξSep q) :=
      continuous_const.inner continuous_id
    intro q hq
    exact isClosed_le hContInn continuous_const |> fun hCl =>
      (closure_minimal (fun x hx => hSepNonposLip x hx) hCl) hq
  have hSepPosFree : 0 < inner ℝ ξSep gNeg := by
    rw [MeasureTheory.L2.inner_def]
    have hCoeSep := MemLp.coeFn_toLp (memLp_of_bounded_aeMeasurable (by norm_num) hSepMeas hSepBdd)
    have hCoeG := hgMemLp.coeFn_toLp (f := gFun)
    have hPt : ∀ᵐ y ∂(volume.restrict (pentagonDomain r)),
        r / 3 ≤ inner ℝ (ξSep y) (gNeg y) := by
      filter_upwards [ae_restrict_mem (isMeasurable_pentagonDomain r), hCoeSep, hCoeG]
        with y hyD hSy hGy
      rw [hSy, hGy]
      dsimp [sepFun, gFun]
      rw [toEuclid2_inner]
      linarith [hyD.2]
    have : IsFiniteMeasure (volume.restrict (pentagonDomain r)) := isFiniteMeasure_pentagonDomain r
    have hIntConst : Integrable (fun _ : ℝ × ℝ => r / 3) (volume.restrict (pentagonDomain r)) :=
      integrable_const _
    have hIntInn : Integrable (fun y => inner ℝ (ξSep y) (gNeg y)) (volume.restrict (pentagonDomain r)) :=
      MeasureTheory.L2.integrable_inner ξSep gNeg
    have hMono := integral_mono_ae hIntConst hIntInn hPt
    rw [integral_const, Measure.real_def, Measure.restrict_apply_univ, smul_eq_mul] at hMono
    have hVol := (volume_pentagonDomain r hr0.le hr1.le).2
    rw [hVol] at hMono
    have hPos : 0 < (1 - r ^ 2 / 2) * (r / 3) := by nlinarith
    linarith
  refine ⟨gNeg, ξSep, hgFree, ?_, ?_, ?_, ?_⟩
  · intro hgCl
    exact (hSepNonposClamp gNeg hgCl).not_gt hSepPosFree
  · intro hgCl
    exact (hSepNonposClamp gNeg (subset_closure hgCl)).not_gt hSepPosFree
  · intro q hq
    exact hSepNonposClamp q (subset_closure hq)
  · intro hPol
    exact (hPol gNeg hgFree).not_gt hSepPosFree

/-!
## 3. Divergence Identity with Trace Term `ch3FreePentagonCutWeight`, `ch3ExteriorEnergy`, and Projection Derivation
-/

lemma ch3FieldFL2_memLp (r : ℝ) (hr0 : 0 < r) :
    MemLp (fun y => toEuclid2 (ch3FieldF y)) 2 (volume.restrict (pentagonDomain r)) := by
  have hMeas : AEStronglyMeasurable (fun y => toEuclid2 (ch3FieldF y))
      (volume.restrict (pentagonDomain r)) := by
    have hContEu : Continuous toEuclid2 := by
      have hEq : toEuclid2 = fun p : ℝ × ℝ => p.1 • toEuclid2 (1, 0) + p.2 • toEuclid2 (0, 1) := by
        ext p i; fin_cases i <;> simp [toEuclid2]
      rw [hEq]
      exact (continuous_fst.smul continuous_const).add (continuous_snd.smul continuous_const)
    have hmSum : Measurable (fun y : ℝ × ℝ => y.1 + y.2) := measurable_fst.add measurable_snd
    have hmFactor : Measurable (fun y : ℝ × ℝ => 3 / 2 - 1 / (y.1 + y.2) ^ 2) :=
      measurable_const.sub (measurable_const.div (hmSum.pow_const 2))
    have hmOuter : Measurable (fun t : ℝ => (3 * t - 1) / 2) :=
      ((measurable_const.mul measurable_id).sub measurable_const).div_const 2
    have hmF : Measurable ch3FieldF :=
      Measurable.ite (measurableSet_lt hmSum measurable_const)
        ((hmFactor.mul measurable_fst).prodMk (hmFactor.mul measurable_snd))
        ((hmOuter.comp measurable_fst).prodMk (hmOuter.comp measurable_snd))
    exact hContEu.comp_aestronglyMeasurable hmF.aestronglyMeasurable
  have hBdd : ∀ᵐ y ∂(volume.restrict (pentagonDomain r)), ‖toEuclid2 (ch3FieldF y)‖ ≤ 4 + 2 / r ^ 2 := by
    filter_upwards [ae_restrict_mem (isMeasurable_pentagonDomain r)] with y hy
    have hS : r < y.1 + y.2 := hy.2
    have hC1 : |(ch3FieldF y).1| ≤ 2 + 1 / r ^ 2 := by
      dsimp [ch3FieldF]
      split_ifs with hlt
      · have hInv : 1 / (y.1 + y.2) ^ 2 ≤ 1 / r ^ 2 :=
          one_div_le_one_div_of_le (sq_pos_of_pos hr0) (pow_le_pow_left₀ hr0.le hS.le 2)
        have hFac : |3 / 2 - 1 / (y.1 + y.2) ^ 2| ≤ 3 / 2 + 1 / r ^ 2 := by
          rw [abs_le]; constructor <;> linarith [show 0 ≤ 1 / (y.1 + y.2) ^ 2 by positivity]
        calc |(3 / 2 - 1 / (y.1 + y.2) ^ 2) * y.1|
            = |3 / 2 - 1 / (y.1 + y.2) ^ 2| * |y.1| := abs_mul _ _
          _ ≤ (3 / 2 + 1 / r ^ 2) * 1 :=
              mul_le_mul hFac (abs_le.mpr ⟨by linarith [hy.1.1.1], by linarith [hy.1.1.2]⟩)
                (abs_nonneg _) (by positivity)
          _ ≤ 2 + 1 / r ^ 2 := by linarith
      · rw [abs_le]; constructor <;> linarith [hy.1.1.1, hy.1.1.2, show 0 ≤ 1 / r ^ 2 by positivity]
    have hC2 : |(ch3FieldF y).2| ≤ 2 + 1 / r ^ 2 := by
      dsimp [ch3FieldF]
      split_ifs with hlt
      · have hInv : 1 / (y.1 + y.2) ^ 2 ≤ 1 / r ^ 2 :=
          one_div_le_one_div_of_le (sq_pos_of_pos hr0) (pow_le_pow_left₀ hr0.le hS.le 2)
        have hFac : |3 / 2 - 1 / (y.1 + y.2) ^ 2| ≤ 3 / 2 + 1 / r ^ 2 := by
          rw [abs_le]; constructor <;> linarith [show 0 ≤ 1 / (y.1 + y.2) ^ 2 by positivity]
        calc |(3 / 2 - 1 / (y.1 + y.2) ^ 2) * y.2|
            = |3 / 2 - 1 / (y.1 + y.2) ^ 2| * |y.2| := abs_mul _ _
          _ ≤ (3 / 2 + 1 / r ^ 2) * 1 :=
              mul_le_mul hFac (abs_le.mpr ⟨by linarith [hy.1.2.1], by linarith [hy.1.2.2]⟩)
                (abs_nonneg _) (by positivity)
          _ ≤ 2 + 1 / r ^ 2 := by linarith
      · rw [abs_le]; constructor <;> linarith [hy.1.2.1, hy.1.2.2, show 0 ≤ 1 / r ^ 2 by positivity]
    have hSq : ‖toEuclid2 (ch3FieldF y)‖ ^ 2 ≤ (4 + 2 / r ^ 2) ^ 2 := by
      rw [toEuclid2_norm_sq]
      have h1 : (ch3FieldF y).1 ^ 2 ≤ (2 + 1 / r ^ 2) ^ 2 := by nlinarith [sq_abs (ch3FieldF y).1, abs_nonneg (ch3FieldF y).1]
      have h2 : (ch3FieldF y).2 ^ 2 ≤ (2 + 1 / r ^ 2) ^ 2 := by nlinarith [sq_abs (ch3FieldF y).2, abs_nonneg (ch3FieldF y).2]
      have hC : 0 ≤ (2 + 1 / r ^ 2) ^ 2 := sq_nonneg _
      rw [show 4 + 2 / r ^ 2 = 2 * (2 + 1 / r ^ 2) by ring, mul_pow]
      linarith only [h1, h2, hC]
    exact (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp hSq
  exact memLp_of_bounded_aeMeasurable (by positivity) hMeas hBdd

/-- Canonical `L^2(D_r; ℝ^2)` embedding of the target vector field `F(y)` on `pentagonDomain r` (`0 < r`). -/
noncomputable def ch3FieldFL2 (r : ℝ) (hr0 : 0 < r) : Ch3PentagonL2 r :=
  (ch3FieldFL2_memLp r hr0).toLp _

/-- Helper: boundedness & `MemLp 2` of `toEuclid2 ∘ grad2D u` for any Lipschitz continuous `u` a.e. differentiable on `D_r`. -/
lemma grad2D_memLp_pentagon (r : ℝ) (u : ℝ × ℝ → ℝ)
    (hLip : IsLipschitzOnSquare u)
    (hDiff : ∀ᵐ y ∂(volume.restrict (pentagonDomain r)), DifferentiableAt ℝ u y) :
    MemLp (fun y => toEuclid2 (grad2D u y)) 2 (volume.restrict (pentagonDomain r)) := by
  have hMeas : AEStronglyMeasurable (fun y => toEuclid2 (grad2D u y))
      (volume.restrict (pentagonDomain r)) := by
    have hContEu : Continuous toEuclid2 := by
      have hEq : toEuclid2 = fun p : ℝ × ℝ => p.1 • toEuclid2 (1, 0) + p.2 • toEuclid2 (0, 1) := by
        ext p i; fin_cases i <;> simp [toEuclid2]
      rw [hEq]
      exact (continuous_fst.smul continuous_const).add (continuous_snd.smul continuous_const)
    have hmG : Measurable (grad2D u) :=
      (measurable_fderiv_apply_const ℝ u (1, 0)).prodMk (measurable_fderiv_apply_const ℝ u (0, 1))
    exact hContEu.comp_aestronglyMeasurable hmG.aestronglyMeasurable
  let L : ℝ := Classical.choose hLip
  have hLspec := Classical.choose_spec hLip
  have hL0 : 0 ≤ L := hLspec.1
  have hBdd : ∀ᵐ y ∂(volume.restrict (pentagonDomain r)), ‖toEuclid2 (grad2D u y)‖ ≤ 2 * L := by
    filter_upwards [ae_restrict_mem (isMeasurable_pentagonDomain r), hDiff] with y hyD hyDiff
    have hySq : y ∈ unitClosedSquare := ⟨⟨hyD.1.1.1.le, hyD.1.1.2.le⟩, ⟨hyD.1.2.1.le, hyD.1.2.2.le⟩⟩
    have hc1 : |(grad2D u y).1| ≤ L := by
      have hd1 : HasDerivAt (fun t : ℝ => u (y.1 + t, y.2)) (grad2D u y).1 0 := by
        have hPath : HasDerivAt (fun t : ℝ => (y.1 + t, y.2)) (1, 0) 0 :=
          (((hasDerivAt_const 0 y.1).add (hasDerivAt_id 0)).prodMk (hasDerivAt_const 0 y.2)).congr_deriv
            (by ext <;> simp)
        exact hyDiff.hasFDerivAt.comp_hasDerivAt_of_eq (0 : ℝ) hPath
          (by simp only [add_zero])
      have hLim : Tendsto (fun t : ℝ => |(u (y.1 + t, y.2) - u y) / t|)
          (nhdsWithin 0 (Set.Ioo 0 (1 - y.1))) (nhds |(grad2D u y).1|) := by
        have hSub : nhdsWithin (0 : ℝ) (Set.Ioo 0 (1 - y.1)) ≤ nhdsWithin 0 ({0}ᶜ) :=
          nhdsWithin_mono 0 (fun t ht h0 => by subst h0; exact (lt_irrefl 0) ht.1)
        exact continuous_abs.continuousAt.tendsto.comp
          ((hd1.tendsto_slope_zero.mono_left hSub).congr'
            (Eventually.of_forall fun t => by simp [smul_eq_mul, div_eq_mul_inv, mul_comm]))
      have hEv : ∀ᶠ t in nhdsWithin (0 : ℝ) (Set.Ioo 0 (1 - y.1)),
          |(u (y.1 + t, y.2) - u y) / t| ≤ L := by
        refine eventually_nhdsWithin_of_forall fun t ht => ?_
        have hPt : (y.1 + t, y.2) ∈ unitClosedSquare :=
          ⟨⟨by linarith [hyD.1.1.1, ht.1], by linarith [ht.2]⟩, ⟨hyD.1.2.1.le, hyD.1.2.2.le⟩⟩
        rw [abs_div, abs_of_pos ht.1]
        refine div_le_of_le_mul₀ ht.1.le hL0 ?_
        have hLipPt := hLspec.2 (y.1 + t, y.2) hPt y hySq
        have hEq1 : |(y.1 + t) - y.1| + |y.2 - y.2| = t := by
          rw [add_sub_cancel_left, sub_self, abs_zero, add_zero, abs_of_pos ht.1]
        simpa only [hEq1] using hLipPt
      have : (nhdsWithin (0 : ℝ) (Set.Ioo 0 (1 - y.1))).NeBot :=
        mem_closure_iff_nhdsWithin_neBot.mp (by
          rw [closure_Ioo (a := 0) (b := 1 - y.1) (ne_of_lt (sub_pos.mpr hyD.1.1.2))]
          exact ⟨le_rfl, (sub_pos.mpr hyD.1.1.2).le⟩)
      exact le_of_tendsto hLim hEv
    have hc2 : |(grad2D u y).2| ≤ L := by
      have hd2 : HasDerivAt (fun t : ℝ => u (y.1, y.2 + t)) (grad2D u y).2 0 := by
        have hPath : HasDerivAt (fun t : ℝ => (y.1, y.2 + t)) (0, 1) 0 :=
          ((hasDerivAt_const 0 y.1).prodMk ((hasDerivAt_const 0 y.2).add (hasDerivAt_id 0))).congr_deriv
            (by ext <;> simp)
        exact hyDiff.hasFDerivAt.comp_hasDerivAt_of_eq (0 : ℝ) hPath
          (by simp only [add_zero])
      have hLim : Tendsto (fun t : ℝ => |(u (y.1, y.2 + t) - u y) / t|)
          (nhdsWithin 0 (Set.Ioo 0 (1 - y.2))) (nhds |(grad2D u y).2|) := by
        have hSub : nhdsWithin (0 : ℝ) (Set.Ioo 0 (1 - y.2)) ≤ nhdsWithin 0 ({0}ᶜ) :=
          nhdsWithin_mono 0 (fun t ht h0 => by subst h0; exact (lt_irrefl 0) ht.1)
        exact continuous_abs.continuousAt.tendsto.comp
          ((hd2.tendsto_slope_zero.mono_left hSub).congr'
            (Eventually.of_forall fun t => by simp [smul_eq_mul, div_eq_mul_inv, mul_comm]))
      have hEv : ∀ᶠ t in nhdsWithin (0 : ℝ) (Set.Ioo 0 (1 - y.2)),
          |(u (y.1, y.2 + t) - u y) / t| ≤ L := by
        refine eventually_nhdsWithin_of_forall fun t ht => ?_
        have hPt : (y.1, y.2 + t) ∈ unitClosedSquare :=
          ⟨⟨hyD.1.1.1.le, hyD.1.1.2.le⟩, ⟨by linarith [hyD.1.2.1, ht.1], by linarith [ht.2]⟩⟩
        rw [abs_div, abs_of_pos ht.1]
        refine div_le_of_le_mul₀ ht.1.le hL0 ?_
        have hLipPt := hLspec.2 (y.1, y.2 + t) hPt y hySq
        have hEq2 : |y.1 - y.1| + |(y.2 + t) - y.2| = t := by
          rw [sub_self, abs_zero, zero_add, add_sub_cancel_left, abs_of_pos ht.1]
        simpa only [hEq2] using hLipPt
      have : (nhdsWithin (0 : ℝ) (Set.Ioo 0 (1 - y.2))).NeBot :=
        mem_closure_iff_nhdsWithin_neBot.mp (by
          rw [closure_Ioo (a := 0) (b := 1 - y.2) (ne_of_lt (sub_pos.mpr hyD.1.2.2))]
          exact ⟨le_rfl, (sub_pos.mpr hyD.1.2.2).le⟩)
      exact le_of_tendsto hLim hEv
    have hSq : ‖toEuclid2 (grad2D u y)‖ ^ 2 ≤ (2 * L) ^ 2 := by
      rw [toEuclid2_norm_sq]
      nlinarith [sq_abs (grad2D u y).1, sq_abs (grad2D u y).2, abs_nonneg (grad2D u y).1, abs_nonneg (grad2D u y).2]
    exact (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp hSq
  exact memLp_of_bounded_aeMeasurable (by positivity) hMeas hBdd

/-- Canonical `L^2(D_r; ℝ^2)` embedding of `grad2D u` for any Lipschitz `u` differentiable a.e. on `D_r`. -/
noncomputable def grad2DToPentagonL2 (r : ℝ) (u : ℝ × ℝ → ℝ)
    (hLip : IsLipschitzOnSquare u)
    (hDiff : ∀ᵐ y ∂(volume.restrict (pentagonDomain r)), DifferentiableAt ℝ u y) :
    Ch3PentagonL2 r :=
  (grad2D_memLp_pentagon r u hLip hDiff).toLp _

lemma grad2DToPentagonL2_mem_freeCone (r : ℝ) (u : ℝ × ℝ → ℝ)
    (hConv : ConvexOn ℝ unitClosedSquare u)
    (hCont : ContinuousOn u unitClosedSquare) (hLip : IsLipschitzOnSquare u)
    (hDiff : ∀ᵐ y ∂(volume.restrict (pentagonDomain r)), DifferentiableAt ℝ u y) :
    grad2DToPentagonL2 r u hLip hDiff ∈ ch3FreeConvexGradConeLip r := by
  refine ⟨u, hConv, hCont, hLip, hDiff, ?_⟩
  exact MemLp.coeFn_toLp (grad2D_memLp_pentagon r u hLip hDiff)

/-- Boundary cut-trace weight `|D_r| / |C_r| = (1 - r^2 / 2) / (√2 r)` appearing on the artificial SW cut `C_r`. -/
noncomputable def ch3FreePentagonCutWeight (r : ℝ) : ℝ :=
  (1 - r ^ 2 / 2) / (Real.sqrt 2 * r)

/-- Exact identity between Rochet–Choné SW cut flux at supporting slope `p = a - κ(r)` and `-ch3FreePentagonCutWeight r`. -/
theorem ch3_cutFlux_at_kappa (a r : ℝ) (hr : r ≠ 0) :
    rcCutFlux a r (a - kappa r) = -ch3FreePentagonCutWeight r := by
  unfold rcCutFlux kappa ch3FreePentagonCutWeight
  field_simp [hr, Real.sqrt_ne_zero'.mpr (by norm_num : (0 : ℝ) < 2)]
  ring

/-- True **Free-Cone Divergence Identity on `D_r`** (including the nonzero artificial-cut trace term `|D_r|/|C_r| ∫_{C_r} φ dℋ¹`!):
for any Lipschitz continuous `φ` on `[0, 1]^2`, integrating `div(F(y) - y) = 1` against `φ` yields
`∫_{D_r} φ - (|D_r|/|C_r|) ∫_{C_r} φ dℋ¹ = - ∫_{D_r} ∇φ ⋅ (F(y) - y)`. -/
structure Ch3FreePentagonDivergenceIdentity (r : ℝ) (φ : ℝ × ℝ → ℝ) : Prop where
  hIntPhi : IntegrableOn φ (pentagonDomain r) volume
  hGradInt : IntegrableOn (fun y => (grad2D φ y).1 * (ch3AuxDivField y).1 +
      (grad2D φ y).2 * (ch3AuxDivField y).2) (pentagonDomain r) volume
  hDivFree :
    (∫ y in pentagonDomain r, φ y) - ch3FreePentagonCutWeight r * chordIntegral r φ =
      - ∫ y in pentagonDomain r,
          ((grad2D φ y).1 * (ch3AuxDivField y).1 + (grad2D φ y).2 * (ch3AuxDivField y).2)

/-- Class of divergence identities on `D_r` across convex continuous Lipschitz test potentials `φ` on `[0, 1]^2`
(NO clamping or zero-trace constraint on `φ`). -/
def Ch3FreePentagonDivClass (r : ℝ) : Prop :=
  ∀ φ : ℝ × ℝ → ℝ, ConvexOn ℝ unitClosedSquare φ → ContinuousOn φ unitClosedSquare →
    IsLipschitzOnSquare φ → Ch3FreePentagonDivergenceIdentity r φ

/-- Reduced Ch. 3 exterior quadratic energy `E_ext(g) = (1/2) ‖g - F‖_{L^2(D_r)}^2`. -/
noncomputable def ch3ExteriorEnergy (r : ℝ) (hr0 : 0 < r) (g : Ch3PentagonL2 r) : ℝ :=
  (1 / 2 : ℝ) * ‖g - ch3FieldFL2 r hr0‖ ^ 2

/-- Shift-invariant potential-form exterior energy `(1/2) ∫_{D_r} |∇v - (F + a e)|^2` (invariant under `v ↦ v - a(y₁+y₂) + c₀`). -/
noncomputable def ch3ExteriorPotentialEnergy (r a : ℝ) (v : ℝ × ℝ → ℝ) : ℝ :=
  (1 / 2 : ℝ) * ∫ y in pentagonDomain r,
    ((grad2D v y).1 - (ch3TargetField a y).1) ^ 2 + ((grad2D v y).2 - (ch3TargetField a y).2) ^ 2

theorem ch3ExteriorPotentialEnergy_shift_eq (r a c₀ : ℝ) (hr0 : 0 < r)
    (v : ℝ × ℝ → ℝ) (hLip : IsLipschitzOnSquare v)
    (hDiff : ∀ᵐ y ∂(volume.restrict (pentagonDomain r)), DifferentiableAt ℝ v y) :
    let U : ℝ × ℝ → ℝ := fun y => v y - a * (y.1 + y.2) + c₀
    ∃ hLipU : IsLipschitzOnSquare U,
    ∃ hDiffU : (∀ᵐ y ∂(volume.restrict (pentagonDomain r)), DifferentiableAt ℝ U y),
    ch3ExteriorPotentialEnergy r a v =
      ch3ExteriorEnergy r hr0 (grad2DToPentagonL2 r U hLipU hDiffU) := by
  intro U
  have hDiffU : ∀ᵐ y ∂(volume.restrict (pentagonDomain r)), DifferentiableAt ℝ U y := by
    filter_upwards [hDiff] with y hy
    exact (hy.sub ((differentiableAt_fst.add differentiableAt_snd).const_mul a)).add
      (differentiableAt_const c₀)
  have hLipU : IsLipschitzOnSquare U := by
    have hLin : IsLipschitzOnSquare (fun y : ℝ × ℝ => (-a) * (y.1 + y.2) + c₀) := by
      refine ⟨|a|, abs_nonneg a, fun x _ y _ => ?_⟩
      have hEq : (-a) * (x.1 + x.2) + c₀ - ((-a) * (y.1 + y.2) + c₀) =
          (-a) * ((x.1 - y.1) + (x.2 - y.2)) := by ring
      rw [hEq, abs_mul, abs_neg]
      exact mul_le_mul_of_nonneg_left (abs_add_le _ _) (abs_nonneg a)
    have hEqFn : U = fun y => v y + ((-a) * (y.1 + y.2) + c₀) := by ext y; dsimp [U]; ring
    rw [hEqFn]
    exact isLipschitzOnSquare_add hLip hLin
  refine ⟨hLipU, hDiffU, ?_⟩
  let gU := grad2DToPentagonL2 r U hLipU hDiffU
  change ch3ExteriorPotentialEnergy r a v = ch3ExteriorEnergy r hr0 gU
  unfold ch3ExteriorEnergy ch3ExteriorPotentialEnergy
  congr 1
  rw [← real_inner_self_eq_norm_sq, MeasureTheory.L2.inner_def]
  have hSub := MeasureTheory.Lp.coeFn_sub gU (ch3FieldFL2 r hr0)
  have hCoeU := MemLp.coeFn_toLp (grad2D_memLp_pentagon r U hLipU hDiffU)
  have hCoeF := MemLp.coeFn_toLp (ch3FieldFL2_memLp r hr0)
  refine integral_congr_ae ?_
  filter_upwards [hSub, hCoeU, hCoeF, hDiff] with y hySub hyU hyF hyDiff
  have hUgrad : grad2D U y = ((grad2D v y).1 - a, (grad2D v y).2 - a) := by
    let Lin : ℝ × ℝ →L[ℝ] ℝ := a • (ContinuousLinearMap.fst ℝ ℝ ℝ + ContinuousLinearMap.snd ℝ ℝ ℝ)
    have hfd : fderiv ℝ U y = fderiv ℝ v y - Lin := by
      have hFun : U = fun w => v w - Lin w + c₀ := by ext w; simp [U, Lin, smul_eq_mul, mul_add]
      rw [hFun]
      exact ((hyDiff.hasFDerivAt.sub Lin.hasFDerivAt).add_const c₀).fderiv
    ext <;> simp [grad2D, hfd, Lin, smul_eq_mul]
  change ((grad2D v y).1 - (ch3TargetField a y).1) ^ 2 +
      ((grad2D v y).2 - (ch3TargetField a y).2) ^ 2 =
    inner ℝ ((gU - ch3FieldFL2 r hr0) y) ((gU - ch3FieldFL2 r hr0) y)
  rw [hySub, Pi.sub_apply]
  have hUval : gU y = toEuclid2 (grad2D U y) := hyU
  have hFval : ch3FieldFL2 r hr0 y = toEuclid2 (ch3FieldF y) := hyF
  rw [hUval, hFval]
  rw [← toEuclid2_sub, real_inner_self_eq_norm_sq, toEuclid2_norm_sq, hUgrad]
  dsimp [ch3TargetField]; ring

private lemma grad2D_sub_linear (v : ℝ × ℝ → ℝ) (y : ℝ × ℝ)
    (hv : DifferentiableAt ℝ v y) (a : ℝ) :
    grad2D (fun w => v w - a * (w.1 + w.2)) y = ((grad2D v y).1 - a, (grad2D v y).2 - a) := by
  let Lin : ℝ × ℝ →L[ℝ] ℝ := a • (ContinuousLinearMap.fst ℝ ℝ ℝ + ContinuousLinearMap.snd ℝ ℝ ℝ)
  have hfd : fderiv ℝ (fun w => v w - a * (w.1 + w.2)) y = fderiv ℝ v y - Lin := by
    have hFun : (fun w => v w - a * (w.1 + w.2)) = fun w => v w - Lin w := by
      ext w; simp [Lin, smul_eq_mul, mul_add]
    rw [hFun]
    exact (hv.hasFDerivAt.sub Lin.hasFDerivAt).fderiv
  ext <;> simp [grad2D, hfd, Lin, smul_eq_mul]

private lemma pentagonDomain_subset_unitOpenSquare (r : ℝ) :
    pentagonDomain r ⊆ unitOpenSquare := by
  intro y hy; exact hy.1

/-- Exact bridge identity: the cut first variation of Rochet–Choné on `D_r = swOpenExterior r` at supporting
slope `p = a - κ(r)` equals the `L^2(D_r)` Hilbert inner product `⟪∇U - F, ∇φ⟫`! -/
theorem ch3_cutFirstVar_eq_l2_inner_of_div
    (M : Ch2OriginalModel) {r a : ℝ} (hr0 : 0 < r) (ha : 0 < a)
    (U : ℝ × ℝ → ℝ) (hUdef : ∀ y, U y = M.v a y - a * (y.1 + y.2))
    (hLipU : IsLipschitzOnSquare U)
    (hDiffU : ∀ᵐ y ∂(volume.restrict (pentagonDomain r)), DifferentiableAt ℝ U y)
    (φ : ℝ × ℝ → ℝ) (hConvPhi : ConvexOn ℝ unitClosedSquare φ)
    (hContPhi : ContinuousOn φ unitClosedSquare) (hLipPhi : IsLipschitzOnSquare φ)
    (hDivPhi : Ch3FreePentagonDivergenceIdentity r φ) :
    let hDiffPhi : ∀ᵐ y ∂(volume.restrict (pentagonDomain r)), DifferentiableAt ℝ φ y :=
      ae_mono (Measure.restrict_mono (pentagonDomain_subset_unitOpenSquare r) le_rfl)
        (M.hRademacher φ hConvPhi hContPhi hLipPhi)
    rcCutFirstVar (swOpenExterior r) a r (rcCutFlux a r (a - kappa r)) (-1) (M.v a) φ =
      inner ℝ (grad2DToPentagonL2 r U hLipU hDiffU - ch3FieldFL2 r hr0)
        (grad2DToPentagonL2 r φ hLipPhi hDiffPhi) := by
  intro hDiffPhi
  let gU := grad2DToPentagonL2 r U hLipU hDiffU
  let gPhi := grad2DToPentagonL2 r φ hLipPhi hDiffPhi
  have hDiffV : ∀ᵐ y ∂(volume.restrict (pentagonDomain r)), DifferentiableAt ℝ (M.v a) y :=
    ae_mono (Measure.restrict_mono (pentagonDomain_subset_unitOpenSquare r) le_rfl)
      (M.hRademacher (M.v a) (M.hConv a ha) (M.hCont a ha) (M.hLip a ha))
  unfold rcCutFirstVar rcFirstVarOn
  rw [ch3_cutFlux_at_kappa a r hr0.ne']
  change (∫ y in pentagonDomain r, rcFirstVarIntegrand a (M.v a) φ y ∂volume) -
      (-1) * (-ch3FreePentagonCutWeight r) * chordIntegral r φ =
    inner ℝ (gU - ch3FieldFL2 r hr0) gPhi
  have hSplit : ∀ᵐ y ∂(volume.restrict (pentagonDomain r)),
      rcFirstVarIntegrand a (M.v a) φ y =
        inner ℝ ((gU - ch3FieldFL2 r hr0) y) (gPhi y) +
          ((grad2D φ y).1 * (ch3AuxDivField y).1 + (grad2D φ y).2 * (ch3AuxDivField y).2) + φ y := by
    have hSub := MeasureTheory.Lp.coeFn_sub gU (ch3FieldFL2 r hr0)
    have hCoeU := MemLp.coeFn_toLp (grad2D_memLp_pentagon r U hLipU hDiffU)
    have hCoeF := MemLp.coeFn_toLp (ch3FieldFL2_memLp r hr0)
    have hCoePhi := MemLp.coeFn_toLp (grad2D_memLp_pentagon r φ hLipPhi hDiffPhi)
    filter_upwards [hSub, hCoeU, hCoeF, hCoePhi, hDiffV] with y hySub hyU hyF hyPhi hyDiffV
    have hUgrad : grad2D U y = ((grad2D (M.v a) y).1 - a, (grad2D (M.v a) y).2 - a) := by
      have hFun : U = fun w => M.v a w - a * (w.1 + w.2) := funext hUdef
      rw [hFun]
      exact grad2D_sub_linear (M.v a) y hyDiffV a
    rw [hySub, Pi.sub_apply]
    have hUval : gU y = toEuclid2 (grad2D U y) := hyU
    have hFval : ch3FieldFL2 r hr0 y = toEuclid2 (ch3FieldF y) := hyF
    have hPhival : gPhi y = toEuclid2 (grad2D φ y) := hyPhi
    rw [hUval, hFval, hPhival]
    rw [← toEuclid2_sub, toEuclid2_inner, hUgrad]
    dsimp [rcFirstVarIntegrand, ch3AuxDivField]
    ring
  have hInt1 : Integrable (fun y => inner ℝ ((gU - ch3FieldFL2 r hr0) y) (gPhi y))
      (volume.restrict (pentagonDomain r)) :=
    MeasureTheory.L2.integrable_inner (gU - ch3FieldFL2 r hr0) gPhi
  have hInt2 : IntegrableOn (fun y => (grad2D φ y).1 * (ch3AuxDivField y).1 +
      (grad2D φ y).2 * (ch3AuxDivField y).2) (pentagonDomain r) volume := hDivPhi.hGradInt
  have hInt3 : IntegrableOn φ (pentagonDomain r) volume := hDivPhi.hIntPhi
  calc (∫ y in pentagonDomain r, rcFirstVarIntegrand a (M.v a) φ y ∂volume) -
        (-1) * (-ch3FreePentagonCutWeight r) * chordIntegral r φ
      = (∫ y in pentagonDomain r,
          (inner ℝ ((gU - ch3FieldFL2 r hr0) y) (gPhi y) +
            ((grad2D φ y).1 * (ch3AuxDivField y).1 + (grad2D φ y).2 * (ch3AuxDivField y).2) + φ y) ∂volume) -
          ch3FreePentagonCutWeight r * chordIntegral r φ := by
          rw [integral_congr_ae hSplit]; ring
    _ = ((∫ y in pentagonDomain r,
            (inner ℝ ((gU - ch3FieldFL2 r hr0) y) (gPhi y) +
              ((grad2D φ y).1 * (ch3AuxDivField y).1 + (grad2D φ y).2 * (ch3AuxDivField y).2)) ∂volume) +
          (∫ y in pentagonDomain r, φ y ∂volume)) -
          ch3FreePentagonCutWeight r * chordIntegral r φ := by
          exact congrArg (fun t : ℝ => t - ch3FreePentagonCutWeight r * chordIntegral r φ)
            (integral_add (hInt1.add hInt2) hInt3)
    _ = ((∫ y in pentagonDomain r, inner ℝ ((gU - ch3FieldFL2 r hr0) y) (gPhi y) ∂volume) +
          (∫ y in pentagonDomain r,
            ((grad2D φ y).1 * (ch3AuxDivField y).1 + (grad2D φ y).2 * (ch3AuxDivField y).2) ∂volume)) +
          ((∫ y in pentagonDomain r, φ y ∂volume) - ch3FreePentagonCutWeight r * chordIntegral r φ) := by
          have he := integral_add hInt1 hInt2
          change (∫ y in pentagonDomain r,
            inner ℝ ((gU - ch3FieldFL2 r hr0) y) (gPhi y) +
              ((grad2D φ y).1 * (ch3AuxDivField y).1 + (grad2D φ y).2 * (ch3AuxDivField y).2)) = _ at he
          rw [he]
          ring
    _ = (∫ y in pentagonDomain r, inner ℝ ((gU - ch3FieldFL2 r hr0) y) (gPhi y) ∂volume) := by
          rw [hDivPhi.hDivFree]; ring
    _ = inner ℝ (gU - ch3FieldFL2 r hr0) gPhi := (MeasureTheory.L2.inner_def _ _).symm

/-- Helper lemma: given `HasPaidSWChordAt (M.v a) r`, the supporting affine plane has slope `p = a - κ(r) > 0`
and flux `rcCutFlux a r p = -ch3FreePentagonCutWeight r`. -/
lemma swChord_supporting_slope_eq_sub_kappa
    (M : Ch2OriginalModel) {r a : ℝ} (hr0 : 0 < r) (ha : 0 < a)
    (hc : HasPaidSWChordAt (M.v a) r) :
    ∃ h : ℝ, 0 < a - kappa r ∧
      IsSupportingAffine (M.v a) h (a - kappa r, a - kappa r) ∧
      affineContactSet (M.v a) h (a - kappa r, a - kappa r) = swChord r := by
  have hPaid := hc
  obtain ⟨_, h, p, hp, _, hsupp, hcontact⟩ := hPaid
  obtain ⟨hmass, _⟩ := swChord_cutMassBalance_and_slope_le_a M ha hc hp hsupp hcontact
  have hSqr2 : Real.sqrt 2 ≠ 0 := Real.sqrt_ne_zero'.mpr (by norm_num : (0 : ℝ) < 2)
  have hpeq : p = a - kappa r := by
    have hmul : (2 * p - 2 * a - r) * r = r ^ 2 / 2 - 1 := by
      have h1 : ((2 * p - 2 * a - r) / Real.sqrt 2) * (Real.sqrt 2 * r) = (2 * p - 2 * a - r) * r := by
        field_simp [hSqr2]
      linarith
    have hsub : 2 * (p - (a - kappa r)) * r = 0 := by
      unfold kappa
      field_simp [hr0.ne']
      linarith
    have h0 : p - (a - kappa r) = 0 := by
      rcases mul_eq_zero.mp hsub with h2 | hr'
      · linarith
      · exact absurd hr' hr0.ne'
    linarith
  subst hpeq
  exact ⟨h, hp, hsupp, hcontact⟩

/-- **Derived Free-Cone Hilbert Projection & Exterior Energy Minimization (ZERO `hProj` Assumption)**:
Directly from `(M : Ch2OriginalModel)`, a paid SW chord at `r ∈ (0, 1)`, and `Ch3FreePentagonDivClass r`,
`U(y) = M.v a y - a(y₁ + y₂)` minimizes `ch3ExteriorEnergy` over `K_r = ch3FreeConvexGradCone r`,
`∇U` equals the unique Hilbert projection `P_{K_r} F`, and `M(F, ∇U, p) ≤ 0` for all `p ∈ K_r^∘`. -/
theorem ch3_economicU_minimizes_exteriorEnergy_and_isConeProjection
    (M : Ch2OriginalModel) {r a : ℝ} (hr0 : 0 < r) (_hr1 : r < 1) (ha : 0 < a)
    (hc : HasPaidSWChordAt (M.v a) r) (hDiv : Ch3FreePentagonDivClass r) :
    let U : ℝ × ℝ → ℝ := fun y => M.v a y - a * (y.1 + y.2)
    ∃ _hConvU : ConvexOn ℝ unitClosedSquare U,
    ∃ _hContU : ContinuousOn U unitClosedSquare,
    ∃ hLipU : IsLipschitzOnSquare U,
    ∃ hDiffU : (∀ᵐ y ∂(volume.restrict (pentagonDomain r)), DifferentiableAt ℝ U y),
    let gU := grad2DToPentagonL2 r U hLipU hDiffU
    gU ∈ ch3FreeConvexGradCone r ∧
    IsConeProjection (ch3FreeConvexGradCone r) (ch3FieldFL2 r hr0) gU ∧
    (∀ q ∈ ch3FreeConvexGradCone r, ch3ExteriorEnergy r hr0 gU ≤ ch3ExteriorEnergy r hr0 q) ∧
    (∀ q ∈ ch3FreeConvexGradCone r, inner ℝ (ch3FieldFL2 r hr0 - gU) q ≤ 0) ∧
    inner ℝ (ch3FieldFL2 r hr0 - gU) gU = 0 ∧
    (∀ p ∈ polarCone (ch3FreeConvexGradCone r), pairedCertScore (ch3FieldFL2 r hr0) gU p ≤ 0) := by
  intro U
  have hConvU : ConvexOn ℝ unitClosedSquare U := by
    refine ⟨(convex_Icc _ _).prod (convex_Icc _ _), fun x hx y hy α β hα hβ hαβ => ?_⟩
    have hV := (M.hConv a ha).2 hx hy hα hβ hαβ
    change M.v a (α • x + β • y) -
        a * ((α * x.1 + β * y.1) + (α * x.2 + β * y.2)) ≤
      α * (M.v a x - a * (x.1 + x.2)) + β * (M.v a y - a * (y.1 + y.2))
    change M.v a (α • x + β • y) ≤ α * M.v a x + β * M.v a y at hV
    nlinarith only [hV]
  have hContU : ContinuousOn U unitClosedSquare :=
    (M.hCont a ha).sub (continuous_const.mul (continuous_fst.add continuous_snd)).continuousOn
  have hLipU : IsLipschitzOnSquare U := by
    have hLin : IsLipschitzOnSquare (fun y : ℝ × ℝ => (-a) * (y.1 + y.2)) := by
      refine ⟨a, ha.le, fun x _ y _ => ?_⟩
      have hEq : (-a) * (x.1 + x.2) - (-a) * (y.1 + y.2) = (-a) * ((x.1 - y.1) + (x.2 - y.2)) := by ring
      rw [hEq, abs_mul, abs_neg, abs_of_pos ha]
      exact mul_le_mul_of_nonneg_left (abs_add_le _ _) ha.le
    have hEqFn : U = fun y => M.v a y + (-a) * (y.1 + y.2) := by ext y; dsimp [U]; ring
    rw [hEqFn]
    exact isLipschitzOnSquare_add (M.hLip a ha) hLin
  have hDiffV : ∀ᵐ y ∂(volume.restrict (pentagonDomain r)), DifferentiableAt ℝ (M.v a) y :=
    ae_mono (Measure.restrict_mono (pentagonDomain_subset_unitOpenSquare r) le_rfl)
      (M.hRademacher (M.v a) (M.hConv a ha) (M.hCont a ha) (M.hLip a ha))
  have hDiffU : ∀ᵐ y ∂(volume.restrict (pentagonDomain r)), DifferentiableAt ℝ U y := by
    filter_upwards [hDiffV] with y hy
    exact hy.sub ((differentiableAt_fst.add differentiableAt_snd).const_mul a)
  refine ⟨hConvU, hContU, hLipU, hDiffU, ?_⟩
  let gU := grad2DToPentagonL2 r U hLipU hDiffU
  have hgULip : gU ∈ ch3FreeConvexGradConeLip r :=
    grad2DToPentagonL2_mem_freeCone r U hConvU hContU hLipU hDiffU
  have hgU : gU ∈ ch3FreeConvexGradCone r := subset_closure hgULip
  obtain ⟨h, hpPos, hsupp, hcontact⟩ := swChord_supporting_slope_eq_sub_kappa M hr0 ha hc
  obtain ⟨_, _, _, hExtGe, hExtV, hExtLin⟩ :=
    M.hMRZ_Eq1_SWCut a r ha hc h (a - kappa r) hpPos hsupp hcontact
  have hLipNonpos : ∀ q ∈ ch3FreeConvexGradConeLip r, inner ℝ (ch3FieldFL2 r hr0 - gU) q ≤ 0 := by
    rintro q ⟨φ, hConvPhi, hContPhi, hLipPhi, _, hqEq⟩
    have hGe := hExtGe φ hConvPhi hContPhi hLipPhi
    have hBr := ch3_cutFirstVar_eq_l2_inner_of_div M hr0 ha U (fun _ => rfl) hLipU hDiffU
      φ hConvPhi hContPhi hLipPhi (hDiv φ hConvPhi hContPhi hLipPhi)
    let gPhi := grad2DToPentagonL2 r φ hLipPhi
      (ae_mono (Measure.restrict_mono (pentagonDomain_subset_unitOpenSquare r) le_rfl)
        (M.hRademacher φ hConvPhi hContPhi hLipPhi))
    have hqgEq : q = gPhi := by
      ext1
      have hCoePhi := MemLp.coeFn_toLp (grad2D_memLp_pentagon r φ hLipPhi
        (ae_mono (Measure.restrict_mono (pentagonDomain_subset_unitOpenSquare r) le_rfl)
          (M.hRademacher φ hConvPhi hContPhi hLipPhi)))
      filter_upwards [hqEq, hCoePhi] with y hyq hyPhi
      exact hyq.trans hyPhi.symm
    rw [hqgEq, show ch3FieldFL2 r hr0 - gU = -(gU - ch3FieldFL2 r hr0) by abel, inner_neg_left]
    linarith
  have hConeNonpos : ∀ q ∈ ch3FreeConvexGradCone r, inner ℝ (ch3FieldFL2 r hr0 - gU) q ≤ 0 := by
    have hContInn : Continuous (fun q : Ch3PentagonL2 r => inner ℝ (ch3FieldFL2 r hr0 - gU) q) :=
      continuous_const.inner continuous_id
    intro q hq
    exact (closure_minimal (fun x hx => hLipNonpos x hx) (isClosed_le hContInn continuous_const)) hq
  have hSelfZero : inner ℝ (ch3FieldFL2 r hr0 - gU) gU = 0 := by
    let φLin : ℝ × ℝ → ℝ := fun y => 0 + (-a) * (y.1 + y.2)
    have hConvLin : ConvexOn ℝ unitClosedSquare φLin := by
      refine ⟨(convex_Icc _ _).prod (convex_Icc _ _), fun x _ y _ α β _ _ _ => ?_⟩
      change 0 + (-a) * ((α * x.1 + β * y.1) + (α * x.2 + β * y.2)) ≤
        α * (0 + (-a) * (x.1 + x.2)) + β * (0 + (-a) * (y.1 + y.2))
      nlinarith
    have hContLin : ContinuousOn φLin unitClosedSquare :=
      (continuous_const.add (continuous_const.mul (continuous_fst.add continuous_snd))).continuousOn
    have hLipLin : IsLipschitzOnSquare φLin := by
      refine ⟨a, ha.le, fun x _ y _ => ?_⟩
      dsimp [φLin]
      rw [show (0 + (-a) * (x.1 + x.2)) - (0 + (-a) * (y.1 + y.2)) = (-a) * ((x.1 - y.1) + (x.2 - y.2)) by ring,
        abs_mul, abs_neg, abs_of_pos ha]
      exact mul_le_mul_of_nonneg_left (abs_add_le _ _) ha.le
    have hBrU := ch3_cutFirstVar_eq_l2_inner_of_div M hr0 ha U (fun _ => rfl) hLipU hDiffU
      U hConvU hContU hLipU (hDiv U hConvU hContU hLipU)
    have hCutU : rcCutFirstVar (swOpenExterior r) a r (rcCutFlux a r (a - kappa r)) (-1) (M.v a) U = 0 := by
      have hVint := M.hRCIntegrable (pentagonDomain r) (pentagonDomain_subset_unitOpenSquare r)
        (isMeasurable_pentagonDomain r) a ha.le (M.v a) (M.v a)
        (M.hConv a ha) (M.hCont a ha) (M.hLip a ha) (M.hConv a ha) (M.hCont a ha) (M.hLip a ha)
      have hLint := M.hRCIntegrable (pentagonDomain r) (pentagonDomain_subset_unitOpenSquare r)
        (isMeasurable_pentagonDomain r) a ha.le (M.v a) φLin
        (M.hConv a ha) (M.hCont a ha) (M.hLip a ha) hConvLin hContLin hLipLin
      have hChordAdd : chordIntegral r U = chordIntegral r (M.v a) + chordIntegral r φLin := by
        unfold chordIntegral
        have hSub : ∀ x ∈ Set.Icc (0 : ℝ) r, (x, r - x) ∈ unitClosedSquare := fun x hx =>
          ⟨⟨hx.1, hx.2.trans _hr1.le⟩, ⟨sub_nonneg.mpr hx.2, by linarith [hx.1, _hr1]⟩⟩
        have hcV : ContinuousOn (fun x => M.v a (x, r - x)) (Set.Icc (0 : ℝ) r) :=
          (M.hCont a ha).comp (continuous_id.prodMk (continuous_const.sub continuous_id)).continuousOn hSub
        have hcL : ContinuousOn (fun x => φLin (x, r - x)) (Set.Icc (0 : ℝ) r) :=
          hContLin.comp (continuous_id.prodMk (continuous_const.sub continuous_id)).continuousOn hSub
        have hiV : IntervalIntegrable (fun x => M.v a (x, r - x)) volume 0 r :=
          hcV.intervalIntegrable_of_Icc hr0.le
        have hiL : IntervalIntegrable (fun x => φLin (x, r - x)) volume 0 r :=
          hcL.intervalIntegrable_of_Icc hr0.le
        have hEqFn : (fun x => U (x, r - x)) = (fun x => M.v a (x, r - x) + φLin (x, r - x)) := by
          funext x; dsimp [U, φLin]; ring
        rw [hEqFn, intervalIntegral.integral_add hiV hiL]
        ring
      have hFirstAdd : rcFirstVarOn (swOpenExterior r) a (M.v a) U =
          rcFirstVarOn (swOpenExterior r) a (M.v a) (M.v a) +
          rcFirstVarOn (swOpenExterior r) a (M.v a) φLin := by
        unfold rcFirstVarOn
        have hEqAe : ∀ᵐ y ∂(volume.restrict (swOpenExterior r)),
            rcFirstVarIntegrand a (M.v a) U y =
              rcFirstVarIntegrand a (M.v a) (M.v a) y + rcFirstVarIntegrand a (M.v a) φLin y := by
          filter_upwards [hDiffV] with y hy
          have hU' : grad2D U y = ((grad2D (M.v a) y).1 + (grad2D φLin y).1,
              (grad2D (M.v a) y).2 + (grad2D φLin y).2) := by
            have h1 := grad2D_sub_linear (M.v a) y hy a
            let Lin : ℝ × ℝ →L[ℝ] ℝ := (-a) • (ContinuousLinearMap.fst ℝ ℝ ℝ + ContinuousLinearMap.snd ℝ ℝ ℝ)
            have hfd : fderiv ℝ φLin y = Lin := by
              have hfun : φLin = fun w => Lin w := by ext w; simp [φLin, Lin, smul_eq_mul, mul_add]
              rw [hfun]
              exact Lin.hasFDerivAt.fderiv
            have h2 : grad2D φLin y = (-a, -a) := by ext <;> simp [grad2D, hfd, Lin, smul_eq_mul]
            have hUeq : (fun w => M.v a w - a * (w.1 + w.2)) = U := rfl
            rw [h2]; dsimp [U] at h1 ⊢; rw [h1]; ext <;> ring
          dsimp [rcFirstVarIntegrand, U, φLin]
          rw [hU']
          ring
        rw [integral_congr_ae hEqAe]
        exact integral_add hVint.2.2.1 hLint.2.2.1
      unfold rcCutFirstVar at hExtV ⊢
      have hL0 := hExtLin 0 (-a)
      unfold rcCutFirstVar at hL0
      change rcFirstVarOn (swOpenExterior r) a (M.v a) U -
          (-1) * rcCutFlux a r (a - kappa r) * chordIntegral r U = 0
      rw [hFirstAdd, hChordAdd]
      linarith [hExtV, hL0]
    rw [show ch3FieldFL2 r hr0 - gU = -(gU - ch3FieldFL2 r hr0) by abel, inner_neg_left]
    linarith
  have hProj : IsConeProjection (ch3FreeConvexGradCone r) (ch3FieldFL2 r hr0) gU := by
    refine ⟨hgU, fun q hq => ?_⟩
    rw [inner_sub_right]
    linarith [hConeNonpos q hq, hSelfZero]
  have hMin : ∀ q ∈ ch3FreeConvexGradCone r, ch3ExteriorEnergy r hr0 gU ≤ ch3ExteriorEnergy r hr0 q := by
    intro q hq
    unfold ch3ExteriorEnergy
    have hSub : q - ch3FieldFL2 r hr0 = (gU - ch3FieldFL2 r hr0) + (q - gU) := by abel
    have hNorm : ‖q - ch3FieldFL2 r hr0‖ ^ 2 =
        ‖gU - ch3FieldFL2 r hr0‖ ^ 2 + 2 * inner ℝ (gU - ch3FieldFL2 r hr0) (q - gU) + ‖q - gU‖ ^ 2 := by
      rw [hSub, norm_add_sq_real]
    have hInn : 0 ≤ inner ℝ (gU - ch3FieldFL2 r hr0) (q - gU) := by
      have h1 := hProj.2 q hq
      rw [show gU - ch3FieldFL2 r hr0 = -(ch3FieldFL2 r hr0 - gU) by abel, inner_neg_left]
      linarith
    nlinarith [sq_nonneg ‖q - gU‖]
  have hPaired : ∀ p ∈ polarCone (ch3FreeConvexGradCone r),
      pairedCertScore (ch3FieldFL2 r hr0) gU p ≤ 0 := by
    intro p hp
    unfold pairedCertScore
    have hInn : inner ℝ gU p ≤ 0 := by rw [real_inner_comm]; exact hp gU hgU
    nlinarith [sq_nonneg ‖ch3FieldFL2 r hr0 - gU - p‖]
  exact ⟨hgU, hProj, hMin, hConeNonpos, hSelfZero, hPaired⟩

private lemma kappa_strictAntiOn_pos : StrictAntiOn kappa (Set.Ioi (0 : ℝ)) := by
  intro x hx y _ hxy
  have hx0 : 0 < x := hx
  have h := one_div_lt_one_div_of_lt (show 0 < 2 * x by positivity) (show 2 * x < 2 * y by linarith)
  unfold kappa
  linarith

/-- **Ch. 3 Reference-Cut Derivation at `(a = 5, r = 1/8)`**:
directly from `(M : Ch2OriginalModel)` (via `unique_critical_threshold_of_rochet_chone M`, `κ(1/8) = 125/32 > 2 > a_*`,
and exact continuation minimality), `v_5` actually has a paid SW chord at `r = 1/8`. -/
theorem ch3_reference_cut_fifth_is_paidSWChord (M : Ch2OriginalModel) :
    HasPaidSWChordAt (M.v 5) (1 / 8) := by
  have hcrit := unique_critical_threshold_of_rochet_chone M
  dsimp only at hcrit
  obtain ⟨hSpos, _, _, haLt2, _, _, _, _⟩ := hcrit
  have hk18 : (2 : ℝ) < kappa (1 / 8) := by unfold kappa; norm_num
  have hkLt : kappa (sSup (paidSWChordSums M.v)) < kappa (1 / 8) := lt_trans haLt2 hk18
  have h18_pos : (0 : ℝ) < 1 / 8 := by norm_num
  have h18_lt_S : (1 / 8 : ℝ) < sSup (paidSWChordSums M.v) := by
    by_contra! hle
    rcases eq_or_lt_of_le hle with heq | hlt
    · rw [heq] at hkLt; exact (lt_irrefl _) hkLt
    · exact hkLt.not_gt (kappa_strictAntiOn_pos hSpos h18_pos hlt)
  have hNe : (paidSWChordSums M.v).Nonempty := by
    by_contra hEmpty
    rw [Set.not_nonempty_iff_eq_empty.mp hEmpty, Real.sSup_empty] at hSpos
    exact (lt_irrefl 0) hSpos
  obtain ⟨s, ⟨a₀, ha₀, hcs⟩, hsGt⟩ := exists_lt_of_lt_csSup hNe h18_lt_S
  obtain ⟨_, hkA₀, _, _, _, _, hStrictExtA₀⟩ :=
    derived_inner_triangle_uniqueness_of_rochet_chone M ha₀ hcs
  have hkS_lt : kappa s < 5 := by
    have hkLe := kappa_strictAntiOn_pos h18_pos (h18_pos.trans hsGt) hsGt
    have hk18_eq : kappa (1 / 8) = 125 / 32 := by unfold kappa; norm_num
    linarith
  have hContMin := derived_exact_continuation_minimality_of_rochet_chone M ha₀ hcs hkS_lt.le
  have hV5Eq : ∀ y ∈ unitClosedSquare, M.v 5 y = continuationProfile a₀ 5 s (M.v a₀) y :=
    hContMin.2.2.2.2.2.2
  have hExcl5 : exclCutoff 5 < 1 / 8 := by
    unfold exclCutoff
    have hSqrt : Real.sqrt (4 * (5 : ℝ) ^ 2 + 6) < 83 / 8 := by
      rw [Real.sqrt_lt' (by norm_num)]
      norm_num
    linarith
  have h5nn : (0 : ℝ) ≤ 5 := by norm_num
  obtain ⟨hd5, _, _, hpos5, _⟩ := innerProfile_hasDerivAt_and_convex h5nn
  have hc5 : Continuous (innerProfile 5) := continuous_iff_continuousAt.mpr fun w => (hd5 w).continuousAt
  have hp0Pos : 0 < innerProfileDeriv 5 (1 / 8) := (hpos5 (1 / 8) hExcl5).1
  have hv18Pos : 0 < innerProfile 5 (1 / 8) := (hpos5 (1 / 8) hExcl5).2
  have hMonoDeriv : ∀ t₁ t₂ : ℝ, 1 / 8 < t₁ → t₁ < t₂ →
      innerProfileDeriv 5 (1 / 8) < innerProfileDeriv 5 t₁ ∧
      innerProfileDeriv 5 t₁ < innerProfileDeriv 5 t₂ := by
    intro t₁ t₂ ht1 ht12
    have he1 := hExcl5.trans ht1
    have he2 := he1.trans ht12
    rw [innerProfileDeriv, ite_eq_right hExcl5.not_ge, innerProfileDeriv, ite_eq_right he1.not_ge,
      innerProfileDeriv, ite_eq_right he2.not_ge]
    have hinv1 : 1 / (2 * t₁) < 1 / (2 * (1 / 8 : ℝ)) :=
      one_div_lt_one_div_of_lt (by norm_num) (by linarith)
    have hinv2 : 1 / (2 * t₂) < 1 / (2 * t₁) :=
      one_div_lt_one_div_of_lt (by linarith) (by linarith)
    constructor <;> linarith
  have hStrict1D : ∀ t : ℝ, t ≠ 1 / 8 →
      innerProfile 5 (1 / 8) + innerProfileDeriv 5 (1 / 8) * (t - 1 / 8) < innerProfile 5 t := by
    intro t htne
    rcases lt_or_gt_of_ne htne with htLt | htGt
    · obtain ⟨c, hcIoo, hcSlope⟩ := exists_deriv_eq_slope (innerProfile 5) htLt
        hc5.continuousOn (fun x _ => (hd5 x).differentiableAt.differentiableWithinAt)
      have hDerivLt : innerProfileDeriv 5 c < innerProfileDeriv 5 (1 / 8) := by
        by_cases hce : c ≤ exclCutoff 5
        · rw [innerProfileDeriv, ite_eq_left hce]; exact hp0Pos
        · have hce' : exclCutoff 5 < c := lt_of_not_ge hce
          rw [innerProfileDeriv, ite_eq_right hce'.not_ge, innerProfileDeriv, ite_eq_right hExcl5.not_ge]
          have hinv : 1 / (2 * (1 / 8 : ℝ)) < 1 / (2 * c) :=
            one_div_lt_one_div_of_lt (by linarith [(exclCutoff_spec_and_kappa_inv h5nn).1]) (by linarith [hcIoo.2])
          linarith [hcIoo.2]
      rw [(hd5 c).deriv, eq_div_iff (sub_ne_zero.mpr htLt.ne')] at hcSlope
      have htDiff : 0 < 1 / 8 - t := sub_pos.mpr htLt
      nlinarith
    · obtain ⟨c, hcIoo, hcSlope⟩ := exists_deriv_eq_slope (innerProfile 5) htGt
        hc5.continuousOn (fun x _ => (hd5 x).differentiableAt.differentiableWithinAt)
      have hDerivGt : innerProfileDeriv 5 (1 / 8) < innerProfileDeriv 5 c :=
        (hMonoDeriv c (c + 1) hcIoo.1 (by linarith)).1
      rw [(hd5 c).deriv, eq_div_iff (sub_ne_zero.mpr htGt.ne')] at hcSlope
      have htDiff : 0 < t - 1 / 8 := sub_pos.mpr htGt
      nlinarith
  have hTa : exclCutoff a₀ < s := by
    by_contra! hle
    have hCutA₀ := (exclCutoff_spec_and_kappa_inv ha₀.le).2.2.2
    have hCutPos := (exclCutoff_spec_and_kappa_inv ha₀.le).1
    rcases eq_or_lt_of_le hle with heq | hlt
    · rw [heq, hCutA₀] at hkA₀; exact (lt_irrefl _) hkA₀
    · have hk : kappa (exclCutoff a₀) < kappa s :=
        kappa_strictAntiOn_pos (h18_pos.trans hsGt) hCutPos hlt
      rw [hCutA₀] at hk
      exact hkA₀.not_gt hk
  have hTs : exclCutoff 5 < s := hExcl5.trans hsGt
  let p₀ : ℝ := innerProfileDeriv 5 (1 / 8)
  let h₀ : ℝ := innerProfile 5 (1 / 8) - p₀ * (1 / 8)
  refine ⟨⟨by norm_num, by norm_num⟩, h₀, p₀, hp0Pos, by dsimp [h₀]; linarith [hv18Pos], ?_, ?_⟩
  · intro y hy
    rw [hV5Eq y hy]
    by_cases hys : coordSum y ≤ s
    · rw [continuationProfile, ite_eq_left hys]
      have hle : innerProfile 5 (1 / 8) + p₀ * (coordSum y - 1 / 8) ≤ innerProfile 5 (coordSum y) := by
        rcases eq_or_ne (coordSum y) (1 / 8) with he | hne
        · rw [he]; ring_nf; exact le_rfl
        · exact (hStrict1D (coordSum y) hne).le
      dsimp [h₀, p₀] at hle ⊢
      simp only [coordSum] at hle ⊢
      nlinarith only [hle]
    · have hgt : s < coordSum y := lt_of_not_ge hys
      rw [continuationProfile, ite_eq_right hys]
      have h1 := hStrictExtA₀ y hy hgt
      have hDer5 : innerProfileDeriv 5 s = innerProfileDeriv a₀ s + (5 - a₀) := by
        rw [innerProfileDeriv, ite_eq_right hTs.not_ge, innerProfileDeriv, ite_eq_right hTa.not_ge]
        ring
      have hStep1 : innerProfile 5 (1 / 8) + p₀ * (s - 1 / 8) < innerProfile 5 s := hStrict1D s hsGt.ne'
      have hDerLt : p₀ < innerProfileDeriv 5 s := by
        rw [show p₀ = innerProfileDeriv 5 (1 / 8) from rfl, innerProfileDeriv, ite_eq_right hExcl5.not_ge,
          innerProfileDeriv, ite_eq_right hTs.not_ge]
        have hinv : 1 / (2 * s) < 1 / (2 * (1 / 8 : ℝ)) :=
          one_div_lt_one_div_of_lt (by norm_num) (by linarith)
        linarith
      dsimp [h₀, p₀] at hStep1 hDerLt ⊢
      simp only [coordSum] at h1 hgt ⊢
      nlinarith [mul_pos (sub_pos.mpr hDerLt) (sub_pos.mpr hgt)]
  · ext y
    simp only [affineContactSet, swChord, Set.mem_ofPred_eq]
    constructor
    · rintro ⟨hy, heq⟩
      refine ⟨hy, ?_⟩
      by_contra hne
      have hStrictY : h₀ + p₀ * y.1 + p₀ * y.2 < M.v 5 y := by
        rw [hV5Eq y hy]
        by_cases hys : coordSum y ≤ s
        · rw [continuationProfile, ite_eq_left hys]
          have h1 := hStrict1D (coordSum y) hne
          dsimp [h₀, p₀] at h1 ⊢
          simp only [coordSum] at h1 ⊢
          nlinarith only [h1]
        · have hgt : s < coordSum y := lt_of_not_ge hys
          rw [continuationProfile, ite_eq_right hys]
          have h1 := hStrictExtA₀ y hy hgt
          have hDer5 : innerProfileDeriv 5 s = innerProfileDeriv a₀ s + (5 - a₀) := by
            rw [innerProfileDeriv, ite_eq_right hTs.not_ge, innerProfileDeriv, ite_eq_right hTa.not_ge]
            ring
          have hStep1 : innerProfile 5 (1 / 8) + p₀ * (s - 1 / 8) < innerProfile 5 s := hStrict1D s hsGt.ne'
          have hDerLt : p₀ < innerProfileDeriv 5 s := by
            rw [show p₀ = innerProfileDeriv 5 (1 / 8) from rfl, innerProfileDeriv, ite_eq_right hExcl5.not_ge,
              innerProfileDeriv, ite_eq_right hTs.not_ge]
            have hinv : 1 / (2 * s) < 1 / (2 * (1 / 8 : ℝ)) :=
              one_div_lt_one_div_of_lt (by norm_num) (by linarith)
            linarith
          dsimp [h₀, p₀] at hStep1 hDerLt ⊢
          simp only [coordSum] at h1 hgt ⊢
          nlinarith [mul_pos (sub_pos.mpr hDerLt) (sub_pos.mpr hgt)]
      linarith
    · rintro ⟨hy, hsum⟩
      refine ⟨hy, ?_⟩
      have hys : coordSum y ≤ s := hsum.trans_le hsGt.le
      rw [hV5Eq y hy, continuationProfile, ite_eq_left hys]
      rw [hsum]
      dsimp only [h₀, p₀]
      change y.1 + y.2 = 1 / 8 at hsum
      nlinarith only [congrArg (fun t => innerProfileDeriv 5 (1 / 8) * t) hsum]

/-- Reference-cut corollary at `(a = 5, r = 1/8)`: unconditionally proves from `(M : Ch2OriginalModel)`
plus `Ch3FreePentagonDivClass (1/8)` that `U_5(y) = M.v 5 y - 5(y₁ + y₂)` realizes the free-cone Hilbert projection
`P_{K_{1/8}} F` and minimizes `ch3ExteriorEnergy` over `ch3FreeConvexGradCone (1/8)`. -/
theorem ch3_reference_cut_fifth_economicU_isConeProjection
    (M : Ch2OriginalModel) (hDiv : Ch3FreePentagonDivClass (1 / 8)) :
    let r : ℝ := 1 / 8
    let U : ℝ × ℝ → ℝ := fun y => M.v 5 y - 5 * (y.1 + y.2)
    ∃ _hConvU : ConvexOn ℝ unitClosedSquare U,
    ∃ _hContU : ContinuousOn U unitClosedSquare,
    ∃ hLipU : IsLipschitzOnSquare U,
    ∃ hDiffU : (∀ᵐ y ∂(volume.restrict (pentagonDomain r)), DifferentiableAt ℝ U y),
    let gU := grad2DToPentagonL2 r U hLipU hDiffU
    gU ∈ ch3FreeConvexGradCone r ∧
    IsConeProjection (ch3FreeConvexGradCone r) (ch3FieldFL2 r (by norm_num)) gU ∧
    (∀ q ∈ ch3FreeConvexGradCone r, ch3ExteriorEnergy r (by norm_num) gU ≤ ch3ExteriorEnergy r (by norm_num) q) := by
  have hc := ch3_reference_cut_fifth_is_paidSWChord M
  obtain ⟨h1, h2, h3, h4, hg, hP, hMin, _⟩ :=
    ch3_economicU_minimizes_exteriorEnergy_and_isConeProjection M
      (r := 1 / 8) (a := 5) (by norm_num) (by norm_num) (by norm_num) hc hDiv
  exact ⟨h1, h2, h3, h4, hg, hP, hMin⟩

end F06FormalEconLab.Ch3


