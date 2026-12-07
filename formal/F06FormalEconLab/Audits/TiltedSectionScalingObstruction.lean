import F06FormalEconLab.Ch6_4.Ch64MainDefs
import Mathlib.Topology.UniformSpace.UniformEmbedding
import Mathlib.Topology.MetricSpace.Pseudo.Lemmas
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

namespace F06FormalEconLab.Audits
open F06FormalEconLab.Ch6_4

/-- Tilted affine perturbation `p̄(t, L) = (h/(2r))(t + r) + (4h/a) L + s`
used in MRZ `arXiv:2412.15505v3` §4 Steps 2–3 (eqs. (37)–(39)) and
CFZ `arXiv:2603.21196v1` §2.2 Lemma 2.6 (`eq. (2.9)`), where `t = (x - x₀)·ξ`,
`L = (x - x₀)·η` (or `d = dist`), `s` is the shift (`|s| < h`), and `a` is the ray length / wall distance. -/
noncomputable def tiltedPlane (h r a s t L : ℝ) : ℝ :=
  (h / (2 * r)) * (t + r) + (4 * h / a) * L + s

/-- Algebraic proof of the **scale-invariant blowup / slab-exit obstruction** in the
MRZ v3 / CFZ Lemma 2.6 tilted section when `L / a` is not controlled as `a → 0`
(e.g. one-ended rays accumulating onto a corner/triangle `(c,0),(c,1),(c+1,0)` in MRZ v4 Remark 1.9):
1. Exact root formula `tiltedPlane = 0 ↔ t = -r - (8L/a) r - (2s/h) r`;
2. Whenever `3 a / 8 < L` (even for arbitrarily small `r > 0`!), the root exits the claimed
   slab `(-2r, 2r)` (`t₀ < -2r`);
3. Whenever `9 a / 8 < L`, the height at `t = 0` exceeds `4 h` (`4h < tiltedPlane h r a s 0 L`),
   violating the claimed uniform height bound `≤ 4h` for every `r > 0`. -/
theorem tiltedPlane_slab_and_height_blowup
    {h r a s L : ℝ} (hh : 0 < h) (hr : 0 < r) (ha : 0 < a) (hs : |s| < h) :
    (∀ t : ℝ, tiltedPlane h r a s t L = 0 ↔
      t = -r - (8 * L / a) * r - (2 * s / h) * r) ∧
    (3 * a / 8 < L →
      ∀ t : ℝ, tiltedPlane h r a s t L = 0 → t < -2 * r) ∧
    (9 * a / 8 < L →
      4 * h < tiltedPlane h r a s 0 L) := by
  have h2r : 2 * r ≠ 0 := by positivity
  refine ⟨?_, ?_, ?_⟩
  · intro t
    unfold tiltedPlane
    constructor
    · intro h0
      have hsub : h * a * (t - (-r - 8 * L / a * r - 2 * s / h * r)) =
          2 * r * a * (h / (2 * r) * (t + r) + 4 * h / a * L + s) := by
        field_simp [hh.ne', hr.ne', ha.ne']
        ring
      rw [h0, mul_zero] at hsub
      rcases mul_eq_zero.mp hsub with hha | hdiff
      · exfalso; exact (mul_pos hh ha).ne' hha
      · linarith
    · intro ht
      rw [ht]
      field_simp [hh.ne', hr.ne', ha.ne']
      ring
  · intro hLa t h0
    unfold tiltedPlane at h0
    have hsub : h * a * (t - (-r - 8 * L / a * r - 2 * s / h * r)) =
        2 * r * a * (h / (2 * r) * (t + r) + 4 * h / a * L + s) := by
      field_simp [hh.ne', hr.ne', ha.ne']
      ring
    rw [h0, mul_zero] at hsub
    have ht : t = -r - (8 * L / a) * r - (2 * s / h) * r := by
      rcases mul_eq_zero.mp hsub with hha | hdiff
      · exfalso; exact (mul_pos hh ha).ne' hha
      · linarith
    rw [ht]
    have h1 : 3 * r < (8 * L / a) * r := by
      have : 3 < 8 * L / a := (lt_div_iff₀ ha).2 (by linarith)
      nlinarith
    have hs_lt := abs_lt.mp hs
    have h2 : -2 * r < (2 * s / h) * r := by
      have : -2 < 2 * s / h := (lt_div_iff₀ hh).2 (by linarith [hs_lt.1])
      nlinarith
    linarith
  · intro hLa
    unfold tiltedPlane
    have hs_lt := abs_lt.mp hs
    have h1 : (9 / 2 : ℝ) * h < (4 * h / a) * L := by
      have hdiv : 9 / 2 < 4 * L / a := (lt_div_iff₀ ha).2 (by linarith)
      calc (9 / 2 : ℝ) * h < (4 * L / a) * h := mul_lt_mul_of_pos_right hdiv hh
        _ = (4 * h / a) * L := by ring
    have heq : (h / (2 * r)) * (0 + r) = h / 2 := by
      rw [zero_add]
      field_simp [hr.ne']
    rw [heq]
    linarith [hs_lt.1]

/-- Contrast with the **untilted** Caffarelli–Lions / F06 §4.4 interior lift `ℓ(t) = (h/(2r))(t + r)`:
its zero is fixed at `t = -r` and its value on `t < r` is strictly `< h`, independently of any
distance `a` or perpendicular transverse displacement `L`. -/
noncomputable def untiltedPlane (h r t : ℝ) : ℝ :=
  (h / (2 * r)) * (t + r)

theorem untiltedPlane_slab_and_height_uniform
    {h r : ℝ} (hh : 0 < h) (hr : 0 < r) :
    (∀ t : ℝ, 0 < untiltedPlane h r t ↔ -r < t) ∧
    (∀ t : ℝ, t < r → untiltedPlane h r t < h) := by
  have hslope : 0 < h / (2 * r) := by positivity
  refine ⟨?_, ?_⟩
  · intro t
    unfold untiltedPlane
    constructor
    · intro hpos
      have := pos_of_mul_pos_right hpos hslope.le
      linarith
    · intro hgt
      exact mul_pos hslope (by linarith)
  · intro t ht
    unfold untiltedPlane
    have hm := mul_lt_mul_of_pos_left (show t + r < 2 * r by linarith) hslope
    have he : h / (2 * r) * (2 * r) = h := by field_simp [hr.ne']
    linarith

/-- Formal verification of F06 Ch. 6.4 (p. 23) global continuous-gradient immunity:
if `G : ℝ × ℝ → ℝ × ℝ` is `K`-Lipschitz on the **open** square `openSquare a`
(which follows inside `Q` from `0 ≤ D²v ≤ 3I` without any boundary `C¹` assumption),
then `G` is uniformly continuous on `openSquare a` and extends canonically to a continuous
`K`-Lipschitz map `F : ℝ × ℝ → ℝ × ℝ` on `closedSquare a = closure (openSquare a)`. -/
private noncomputable def mcShaneScalar (K : ℝ) (S : Set (ℝ × ℝ)) (g : ℝ × ℝ → ℝ) (x : ℝ × ℝ) : ℝ :=
  sInf (Set.image (fun y : ℝ × ℝ => g y + K * dist x y) S)

private theorem mcShaneScalar_spec {K : ℝ} (hK : 0 ≤ K) {S : Set (ℝ × ℝ)}
    (hS : S.Nonempty) {g : ℝ × ℝ → ℝ}
    (hg : ∀ x ∈ S, ∀ y ∈ S, |g x - g y| ≤ K * dist x y) :
    (∀ x ∈ S, mcShaneScalar K S g x = g x) ∧
    (∀ x y : ℝ × ℝ, |mcShaneScalar K S g x - mcShaneScalar K S g y| ≤ K * dist x y) := by
  obtain ⟨y₀, hy₀⟩ := hS
  have hBdd (x : ℝ × ℝ) : BddBelow (Set.image (fun y : ℝ × ℝ => g y + K * dist x y) S) := by
    refine ⟨g y₀ - K * dist x y₀, ?_⟩
    rintro _ ⟨y, hy, rfl⟩
    have hxy := abs_sub_le_iff.mp (hg y hy y₀ hy₀)
    have htri := mul_le_mul_of_nonneg_left (dist_triangle y₀ x y) hK
    rw [dist_comm y₀ y] at htri
    change g y₀ - K * dist x y₀ ≤ g y + K * dist x y
    rw [dist_comm x y₀]
    linarith
  have hNe (x : ℝ × ℝ) : (Set.image (fun y : ℝ × ℝ => g y + K * dist x y) S).Nonempty :=
    ⟨g y₀ + K * dist x y₀, y₀, hy₀, rfl⟩
  have hExt : ∀ x ∈ S, mcShaneScalar K S g x = g x := by
    intro x hx
    unfold mcShaneScalar
    apply le_antisymm
    · have h0 := csInf_le (hBdd x) ⟨x, hx, rfl⟩
      simpa [dist_self] using h0
    · refine le_csInf (hNe x) ?_
      rintro _ ⟨y, hy, rfl⟩
      have hxy := (abs_sub_le_iff.mp (hg x hx y hy)).1
      linarith [dist_comm x y]
  have hLip1 : ∀ x y : ℝ × ℝ, mcShaneScalar K S g x - mcShaneScalar K S g y ≤ K * dist x y := by
    intro x y
    unfold mcShaneScalar
    have hsub : sInf (Set.image (fun z : ℝ × ℝ => g z + K * dist x z) S) - K * dist x y ≤
        sInf (Set.image (fun z : ℝ × ℝ => g z + K * dist y z) S) := by
      refine le_csInf (hNe y) ?_
      rintro _ ⟨z, hz, rfl⟩
      have hle := csInf_le (hBdd x) ⟨z, hz, rfl⟩
      have hmul := mul_le_mul_of_nonneg_left (dist_triangle x y z) hK
      linarith
    linarith
  refine ⟨hExt, fun x y => abs_sub_le_iff.mpr ⟨hLip1 x y, ?_⟩⟩
  rw [dist_comm x y]
  exact hLip1 y x

/-- Formal verification of F06 Ch. 6.4 (p. 23) global continuous-gradient immunity:
if `G : ℝ × ℝ → ℝ × ℝ` is `K`-Lipschitz on the **open** square `openSquare a`
(which follows inside `Q` from `0 ≤ D²v ≤ 3I` without any boundary `C¹` assumption),
then `G` extends via McShane's Lipschitz extension to a globally `K √2`-Lipschitz
(hence `ContinuousOn`) map `F : ℝ × ℝ → ℝ × ℝ` on `closedSquare a`, agreeing with `G` on `openSquare a`. -/
theorem ch64_uniform_lipschitz_extension_on_closedSquare
    {a K : ℝ} (hK : 0 ≤ K) {G : ℝ × ℝ → ℝ × ℝ}
    (hLip : ∀ x ∈ openSquare a, ∀ y ∈ openSquare a, dist (G x) (G y) ≤ K * dist x y) :
    ∃ F : ℝ × ℝ → ℝ × ℝ,
      (∀ x ∈ openSquare a, F x = G x) ∧
      ContinuousOn F (closedSquare a) ∧
      (∀ x : ℝ × ℝ, ∀ y : ℝ × ℝ, dist (F x) (F y) ≤ K * dist x y) := by
  have hS : (openSquare a).Nonempty := ⟨(a + 1 / 2, a + 1 / 2), by
    refine ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩⟩
  have hg1 : ∀ x ∈ openSquare a, ∀ y ∈ openSquare a, |(G x).1 - (G y).1| ≤ K * dist x y := by
    intro x hx y hy
    have h1 : dist (G x).1 (G y).1 ≤ dist (G x) (G y) := by
      simpa only [Prod.dist_eq] using le_max_left (dist (G x).1 (G y).1) (dist (G x).2 (G y).2)
    rw [Real.dist_eq] at h1
    exact h1.trans (hLip x hx y hy)
  have hg2 : ∀ x ∈ openSquare a, ∀ y ∈ openSquare a, |(G x).2 - (G y).2| ≤ K * dist x y := by
    intro x hx y hy
    have h2 : dist (G x).2 (G y).2 ≤ dist (G x) (G y) := by
      simpa only [Prod.dist_eq] using le_max_right (dist (G x).1 (G y).1) (dist (G x).2 (G y).2)
    rw [Real.dist_eq] at h2
    exact h2.trans (hLip x hx y hy)
  obtain ⟨hExt1, hLip1⟩ := mcShaneScalar_spec hK hS hg1
  obtain ⟨hExt2, hLip2⟩ := mcShaneScalar_spec hK hS hg2
  let F : ℝ × ℝ → ℝ × ℝ := fun x =>
    (mcShaneScalar K (openSquare a) (fun y => (G y).1) x,
     mcShaneScalar K (openSquare a) (fun y => (G y).2) x)
  have hF_lip : ∀ x y : ℝ × ℝ, dist (F x) (F y) ≤ K * dist x y := by
    intro x y
    rw [Prod.dist_eq, Real.dist_eq, Real.dist_eq]
    exact max_le (hLip1 x y) (hLip2 x y)
  have hF_cont : Continuous F := by
    rw [Metric.continuous_iff]
    intro x ε hε
    refine ⟨ε / (K + 1), div_pos hε (by positivity), fun y hy => ?_⟩
    calc
      dist (F y) (F x) ≤ K * dist y x := hF_lip y x
      _ < (K + 1) * (ε / (K + 1)) := by
        rcases eq_or_lt_of_le hK with rfl | hKpos
        · simp only [zero_mul]
          exact mul_pos (by positivity) (by positivity)
        · calc K * dist y x < K * (ε / (K + 1)) := mul_lt_mul_of_pos_left hy hKpos
            _ ≤ (K + 1) * (ε / (K + 1)) := by gcongr; linarith
      _ = ε := mul_div_cancel₀ _ (by positivity)
  refine ⟨F, fun x hx => Prod.ext (hExt1 x hx) (hExt2 x hx), hF_cont.continuousOn, hF_lip⟩

end F06FormalEconLab.Audits
