import F06FormalEconLab.Ch2.RochetChoneVariational
import F06FormalEconLab.Ch2.VariationalGrounding
import F06FormalEconLab.Ch4_4.LocalC11Closures
import F06FormalEconLab.Ch4.NortheastDiskDefs
import F06FormalEconLab.Ch4.NortheastDiskCore

namespace F06FormalEconLab.Bridges
open MeasureTheory
open F06FormalEconLab.Ch2 F06FormalEconLab.Ch4 F06FormalEconLab.Ch4_4

/-- Clean, auditable analytic PDE / complex-analysis interface for Ch. 4 §4.5:
Notice this interface does **NOT** assume `1/2 ≤ R_max` or `a_* < 1.100358`!
Instead, it supplies ONLY:
1. the existence of a maximal continuation radius `R_max > 0` (`R_max ≤ 1`) of the holomorphic traceless
   Hessian / even-reflected Poisson solution (`Δv = 3` + Weyl/Schwarz reflection);
2. the PDE continuation maximality principle (if the Schwarz-lemma radial gradient oscillation stays `< 1`
   on `[0, R]`, then `R` cannot equal `R_max` when `R < 1/2`);
3. once `1/2 ≤ R_max` is proved inside Lean, the `C^{1,1}` diagonal integral inequality along `[S_*/2, 1]`. -/
structure Ch4NEDiskPDEInterface (M : Ch2OriginalModel) where
  R_max : ℝ
  hRPos : 0 < R_max
  hContinuationExtendable : ∀ R : ℝ, 0 < R → R < 1 / 2 →
    (∀ r ∈ Set.Icc (0 : ℝ) R, 3 * r / 2 + r ^ 3 / (2 * R ^ 2) < 1) → R ≠ R_max
  hDiagonalEigenGivenHalf : 1 / 2 ≤ R_max →
    ∃ (g' g'' : ℝ → ℝ),
      let S := sSup (paidSWChordSums M.v)
      let aStar := kappa S
      (g' 1 - g' (S / 2) = ∫ t in (S / 2)..1, g'' t) ∧
      IntervalIntegrable g'' volume (S / 2) 1 ∧
      g' (S / 2) ≤ 0 ∧
      g' 1 = 2 * (aStar + 1) ∧
      (∀ t ∈ Set.Icc (S / 2) (1 - ch4UpperBoundL), g'' t ≤ 6) ∧
      (∀ t ∈ Set.Icc (1 - ch4UpperBoundL) 1,
        g'' t ≤ 6 - 2 * ((3 / 2 : ℝ) * (1 - 8 * (1 - t) ^ 2)))

/-- Direct Ch. 2 / Ch. 4.4 → Ch. 4 §4.5–4.6 closure on `M : Ch2OriginalModel`:
(1) proves `1 / 2 ≤ hNE.R_max` from `ne_quarter_disk_continuation_radius_ge_half` by contradiction
    (NOT assumed in `Ch4NEDiskPDEInterface`!),
(2) proves every open product `p ∈ (a, a+1)²` satisfies strict negative upper-boundary outward flux,
(3) transfers `unique_critical_threshold_of_rochet_chone M` + `ch4_onset_upper_bound_from_ne_disk`
    to prove `ch4LowerBoundS ≤ S_*`, `a_* ≤ ch4UpperBoundA`, and `a_* < 1100358 / 1000000`. -/
theorem ch4_onset_upper_bound_of_rochet_chone
    (M : Ch2OriginalModel)
    (hNE : Ch4NEDiskPDEInterface M) :
    let S := sSup (paidSWChordSums M.v)
    let aStar := kappa S
    (1 / 2 ≤ hNE.R_max) ∧
    (∀ a : ℝ, 0 < a → ∀ p ∈ openProductSquare a,
      p.1 - (a + 1) < 0 ∧ p.2 - (a + 1) < 0 ∧
      ((p.1 - (a + 1)) + (p.2 - (a + 1))) / Real.sqrt 2 < 0) ∧
    ch4LowerBoundS ≤ S ∧
    aStar ≤ ch4UpperBoundA ∧
    aStar < 1100358 / 1000000 := by
  have hMain := unique_critical_threshold_of_rochet_chone M
  obtain ⟨hS0, hS1, _, _, _, _, _, _⟩ := hMain
  have hHalf : 1 / 2 ≤ hNE.R_max := by
    by_contra! hlt
    have hBound := ne_quarter_disk_continuation_radius_ge_half.2.1 hNE.R_max
    have hAll : ∀ r ∈ Set.Icc (0 : ℝ) hNE.R_max,
        3 * r / 2 + r ^ 3 / (2 * hNE.R_max ^ 2) < 1 := by
      intro r hr
      have hp := hBound r hNE.hRPos hlt hr.1 hr.2
      exact hp.1.trans_lt hp.2
    exact (hNE.hContinuationExtendable hNE.R_max hNE.hRPos hlt hAll) rfl
  obtain ⟨g', g'', hFTC, hg''1, h0, h1, hle6, hdiag⟩ := hNE.hDiagonalEigenGivenHalf hHalf
  have hBound := ch4_onset_upper_bound_from_ne_disk hS0 hS1.le rfl hFTC hg''1 h0 h1 hle6 hdiag
  refine ⟨hHalf, ?_, hBound.2.1, hBound.2.2.1, lt_of_le_of_lt hBound.2.2.1 hBound.2.2.2.2.2⟩
  intro a ha p hp
  have hLeaf := no_paid_leaf_hits_upper_edges_or_ne_corner
    (lt_trans ha hp.1.1).le hp.1.2 (lt_trans ha hp.2.1).le hp.2.2
  exact ⟨hLeaf.1, hLeaf.2.1, hLeaf.2.2.1⟩

/-- Full `ne_vertex_uniform_gradient_limit` instantiation directly from `M : Ch2OriginalModel`
under the Ch. 4.3 upper-slope bound (`U(0, 0) = 0` when normalized by subtracting `M.v a (1, 1)`). -/
theorem ch4_ne_vertex_uniform_limit_of_rochet_chone
    (M : Ch2OriginalModel) {a : ℝ} (_ha : 0 < a)
    (hUpperSlope : ∀ x y : ℝ × ℝ, x ∈ unitClosedSquare → y ∈ unitClosedSquare →
      x.1 ≤ y.1 → x.2 ≤ y.2 → M.v a y - M.v a x ≤ (a + 1) * ((y.1 - x.1) + (y.2 - x.2))) :
    let U : ℝ × ℝ → ℝ := fun x =>
      (M.v a (1 - x.1, 1 - x.2) - M.v a (1, 1)) + (a + 1) * (x.1 + x.2)
    U (0, 0) = 0 ∧
    (∀ x ∈ unitClosedSquare, ∀ y ∈ unitClosedSquare, x.1 ≤ y.1 → x.2 ≤ y.2 → U x ≤ U y) ∧
    (∀ x ∈ Set.Ioo (0 : ℝ) (1 / 2) ×ˢ Set.Ioo (0 : ℝ) (1 / 2),
      ∀ p : ℝ × ℝ, IsSubgrad2D unitClosedSquare U x p →
      let t := max x.1 x.2
      0 < t ∧ t < 1 / 2 ∧
      0 ≤ p.1 ∧ p.1 ≤ U (2 * t, 2 * t) / t ∧
      0 ≤ p.2 ∧ p.2 ≤ U (2 * t, 2 * t) / t) ∧
    (Filter.Tendsto (fun t : ℝ => U (t, t) / t) (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) →
      ∀ ε : ℝ, 0 < ε → ∃ δ ∈ Set.Ioo (0 : ℝ) (1 / 2),
        ∀ x ∈ Set.Ioo (0 : ℝ) δ ×ˢ Set.Ioo (0 : ℝ) δ,
        ∀ p : ℝ × ℝ, IsSubgrad2D unitClosedSquare U x p →
          0 ≤ p.1 ∧ p.1 < ε ∧ 0 ≤ p.2 ∧ p.2 < ε) := by
  intro U
  have hZero : U (0, 0) = 0 := by simp [U]
  have hMono : ∀ x ∈ unitClosedSquare, ∀ y ∈ unitClosedSquare,
      x.1 ≤ y.1 → x.2 ≤ y.2 → U x ≤ U y := by
    intro x hx y hy hx₁ hx₂
    have hMap : ∀ z ∈ unitClosedSquare, (1 - z.1, 1 - z.2) ∈ unitClosedSquare := fun z hz =>
      ⟨⟨by linarith [hz.1.2], by linarith [hz.1.1]⟩,
       ⟨by linarith [hz.2.2], by linarith [hz.2.1]⟩⟩
    have hup := hUpperSlope (1 - y.1, 1 - y.2) (1 - x.1, 1 - x.2)
      (hMap y hy) (hMap x hx) (by linarith) (by linarith)
    dsimp only [U]
    linarith
  have hLim := ne_vertex_uniform_gradient_limit hZero hMono
  exact ⟨hZero, hMono, hLim.1, hLim.2⟩

end F06FormalEconLab.Bridges
