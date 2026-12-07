import F06FormalEconLab.Ch3_6.RationalCertKernel
import F06FormalEconLab.Ch3_6.ActualStage8AndPeelingCerts

namespace F06FormalEconLab.Ch3_6
open F06FormalEconLab.Ch2 F06FormalEconLab.Ch3

/-- Exact antitonicity of polar cones: tightening `C ⊆ K` enlarges the polar cone `K° ⊆ C°`.
Hence `ξ ∈ C°` does NOT imply `ξ ∈ K°`, explaining why paired clamped-cone certificates
must not be conflated with unconditional free-cone Moreau error balls. -/
theorem polarCone_antitone
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {C K : Set E} (hCK : C ⊆ K) :
    polarCone K ⊆ polarCone C :=
  fun _ hξ q hq => hξ q (hCK hq)

/-- Exact ChatGPT Wave 23 counterexample (`K = ℝ`, `C = {0}`, `f = p = g = 1`, `ξ = 1 ∈ C°`):
`m = 1/2`, yet `‖m‖² - ⟨f, g⟩ = -3/4 < 0` and `1 ∉ K°`. Thus `ξ ∈ polarCone C` cannot yield a
valid free-cone Moreau squared radius `‖m‖² - ⟨f, g⟩` without the clamped assumption `p ∈ C`. -/
theorem free_vs_clamped_polar_counterexample :
    let K : Set ℝ := Set.univ
    let C : Set ℝ := {0}
    let f : ℝ := 1
    let p : ℝ := 1
    let g : ℝ := 1
    let ξ : ℝ := 1
    let m : ℝ := (1 / 2 : ℝ) • (f + g - ξ)
    C ⊆ K ∧
    IsConvexCone K ∧
    IsConvexCone C ∧
    IsConeProjection K f p ∧
    g ∈ K ∧
    ξ ∈ polarCone C ∧
    ξ ∉ polarCone K ∧
    m = 1 / 2 ∧
    ‖m‖ ^ 2 - inner ℝ f g = -(3 / 4 : ℝ) ∧
    ‖m‖ ^ 2 - inner ℝ f g < 0 := by
  dsimp only
  refine ⟨Set.subset_univ _, ?_, ?_, ?_, Set.mem_univ _, ?_, ?_, ?_, ?_, ?_⟩
  · refine ⟨convex_univ, fun _ _ _ _ => Set.mem_univ _⟩
  · refine ⟨convex_singleton 0, ?_⟩
    intro x hx t _
    rcases Set.mem_singleton_iff.mp hx with rfl
    simp
  · refine ⟨Set.mem_univ _, fun q _ => ?_⟩
    simp
  · intro q hq
    rcases Set.mem_singleton_iff.mp hq with rfl
    simp
  · intro hK
    have h1 : inner ℝ (1 : ℝ) 1 ≤ 0 := hK 1 (Set.mem_univ _)
    norm_num [Real.inner_apply] at h1
  · norm_num [smul_eq_mul]
  · norm_num [Real.inner_apply, smul_eq_mul]
  · norm_num [Real.inner_apply, smul_eq_mul]

/-- Explicit logical separation theorem comparing:
(1) Free convex-gradient cone Moreau error ball (`ξ ∈ K°`, unconditional in `p = P_K f`), and
(2) Clamped-cone null refutation (`C ⊆ K`, `z ∈ C°`: conditioned on null `p ∈ C`, refutes `p ∈ C` when `M + 2D > 0`). -/
theorem free_cone_moreau_vs_clamped_paired_bundle
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {K C : Set E} {f p g ξ z : E} {D : ℝ}
    (hConeK : IsConvexCone K) (hSub : C ⊆ K) (hProj : IsConeProjection K f p)
    (hg : g ∈ K) (hξ : ξ ∈ polarCone K) (hz : z ∈ polarCone C) :
    (‖p - (1 / 2 : ℝ) • (f + g - ξ)‖ ^ 2 ≤ (moreauGapSq f g ξ - 2 * inner ℝ g ξ) / 4 ∧
      ‖p - (1 / 2 : ℝ) • (f + g - ξ)‖ ^ 2 ≤ moreauGapSq f g ξ / 2) ∧
    ((p ∈ C → pairedCertScore f g z ≤ -2 * ‖p - (1 / 2 : ℝ) • (f + g - z)‖ ^ 2 ∧
        pairedCertScore f g z ≤ 0) ∧
      (0 ≤ D → D ≤ ‖p - (1 / 2 : ℝ) • (f + g - z)‖ ^ 2 →
        0 < pairedCertScore f g z + 2 * D → p ∉ C)) := by
  have hFree := coneProjection_orthogonality_and_moreau_gap hConeK hProj hg hξ
  have hClamp := pairedCert_exact_identity_and_soundness (D := D) hSub hProj hg hz
  exact ⟨⟨hFree.2.2.2.2.1, hFree.2.2.2.2.2⟩, hClamp.2⟩

/-- Twice signed area of a rational 2D triangle `(a, b, c)` for exact polygonal coverage checks. -/
def triArea2Q (t : (ℚ × ℚ) × (ℚ × ℚ) × (ℚ × ℚ)) : ℚ :=
  let a := t.1
  let b := t.2.1
  let c := t.2.2
  (b.1 - a.1) * (c.2 - a.2) - (b.2 - a.2) * (c.1 - a.1)

/-- Computable exact rational polygon area-coverage checker: every sub-triangle is strictly
positively oriented and their exact rational signed areas sum to `target2Q`. -/
def checkPolygonAreaCoverQ (tris : List ((ℚ × ℚ) × (ℚ × ℚ) × (ℚ × ℚ))) (target2Q : ℚ) : Bool :=
  tris.all (fun t => decide (0 < triArea2Q t)) &&
  decide ((tris.map triArea2Q).sum = target2Q)

private theorem list_map_halves_rat_sum (tris : List ((ℚ × ℚ) × (ℚ × ℚ) × (ℚ × ℚ))) :
    (tris.map (fun t => ((triArea2Q t : ℚ) : ℝ) / 2)).sum = ((tris.map triArea2Q).sum : ℝ) / 2 := by
  induction tris with
  | nil => simp
  | cons hd tl ih =>
    simp only [List.map_cons, List.sum_cons, Rat.cast_add, ih]
    ring

theorem checkPolygonAreaCoverQ_sound
    {tris : List ((ℚ × ℚ) × (ℚ × ℚ) × (ℚ × ℚ))} {target2Q : ℚ}
    (h : checkPolygonAreaCoverQ tris target2Q = true) :
    (∀ t ∈ tris, 0 < ((triArea2Q t : ℚ) : ℝ) / 2) ∧
    ((tris.map (fun t => ((triArea2Q t : ℚ) : ℝ) / 2)).sum = (target2Q : ℝ) / 2) := by
  simp only [checkPolygonAreaCoverQ, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at h
  refine ⟨?_, ?_⟩
  · intro t ht
    have htq : 0 < triArea2Q t := h.1 t ht
    have htr : (0 : ℝ) < (triArea2Q t : ℝ) := by exact_mod_cast htq
    linarith
  · have hsumQ : (tris.map triArea2Q).sum = target2Q := h.2
    have hsumR : ((tris.map triArea2Q).sum : ℝ) = (target2Q : ℝ) := by exact_mod_cast hsumQ
    rw [list_map_halves_rat_sum tris, hsumR]

/-- Kernel-certified strictly outward-rounded 8-digit decimal brackets (`a_*` endpoints) for all
four main §3.6 branches (Stage 8 Core, Dec 6 `19:17` Hull, Stage 8 Poisson, Dec 6 `23:36` Peeling),
preventing inward-rounding transcription errors on printed decimal approximations. -/
theorem outward_decimal_enclosure_sound :
    ((39973076 / 100000000 : ℝ) < kappa (59239703 / 100000000 : ℝ)) ∧
    (kappa (28789 / 50000 : ℝ) < (43655224 / 100000000 : ℝ)) ∧
    (kappa (57622 / 100000 : ℝ) < (43555914 / 100000000 : ℝ)) ∧
    ((39973809 / 100000000 : ℝ) < kappa (29619683 / 50000000 : ℝ)) ∧
    (kappa (57587 / 100000 : ℝ) < (43634902 / 100000000 : ℝ)) ∧
    (kappa (11527107 / 20000000 : ℝ) < (43525386 / 100000000 : ℝ)) := by
  unfold kappa
  norm_num

end F06FormalEconLab.Ch3_6
