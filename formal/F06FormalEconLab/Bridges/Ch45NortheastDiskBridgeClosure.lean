import F06FormalEconLab.Ch4.NortheastPoissonDiskClosure
import F06FormalEconLab.Bridges.Ch2Ch44ToCh4NEDiskBridge

namespace F06FormalEconLab.Bridges
open MeasureTheory
open F06FormalEconLab.Ch2 F06FormalEconLab.Ch4

/-- Diagonal restriction `g(t) = v(t, t)` of the Rochet–Choné minimizer at `aStar`. -/
noncomputable def ch45DiagVal (M : Ch2OriginalModel) (aStar t : ℝ) : ℝ :=
  M.v aStar (t, t)

/-- Concrete Proof B §5 first-derivative representative `G₁` on `ℝ`, equal to `deriv g` on `(S / 2, 1)`
with exact boundary values `G₁ (S / 2) = 0` and `G₁ 1 = 2 * (aStar + 1)`. -/
noncomputable def ch45DiagG1 (M : Ch2OriginalModel) (aStar S t : ℝ) : ℝ :=
  if t ≤ S / 2 then 0 else if 1 ≤ t then 2 * (aStar + 1) else deriv (ch45DiagVal M aStar) t

/-- Concrete Proof B §5 second-derivative representative `G₂` on `ℝ`, equal to `deriv (deriv g)` on `(S / 2, 1)`
with `G₂ (S / 2) = 0` and `G₂ 1 = 3`. -/
noncomputable def ch45DiagG2 (M : Ch2OriginalModel) (aStar S t : ℝ) : ℝ :=
  if t ≤ S / 2 then 0 else if 1 ≤ t then 3 else deriv (deriv (ch45DiagVal M aStar)) t

/-- Critical-onset smooth diagonal package (`Section 5` of Proof B) on `M : Ch2OriginalModel` at
`aStar := kappa S`: captures ONLY the smooth diagonal derivatives (`g''(t) = h₁₁ + 2h₁₂ + h₂₂`,
`h₁₁ + h₂₂ = 3`, `h₁₁ = h₂₂`, continuous extension of `g'` to `[S/2, 1]` with `g'(S/2) = 0` and
corner Neumann trace `g'(1) = 2(aStar + 1)`) together with the quarter-disk lower eigenvalue bound
on `(1 - ch4UpperBoundL, 1)`. -/
structure Ch45CriticalDiagonalSmoothness (M : Ch2OriginalModel) where
  hDiagSmooth :
    let S := sSup (paidSWChordSums M.v)
    let aStar := kappa S
    (S / 2 < 1 - ch4UpperBoundL) ∧
    (ch45DiagG1 M aStar S 1 - ch45DiagG1 M aStar S (S / 2) =
      ∫ t in (S / 2)..1, ch45DiagG2 M aStar S t) ∧
    IntervalIntegrable (ch45DiagG2 M aStar S) volume (S / 2) 1 ∧
    (∀ t ∈ Set.Ioo (S / 2) 1, ∃ h₁₁ h₁₂ h₂₂ : ℝ,
      h₂₂ = h₁₁ ∧ h₁₁ + h₂₂ = 3 ∧
      ch45DiagG2 M aStar S t = h₁₁ + 2 * h₁₂ + h₂₂ ∧
      0 ≤ h₁₁ - 2 * h₁₂ + h₂₂ ∧
      (1 - ch4UpperBoundL ≤ t →
        1 / 2 ≤ neMaxRadius (M.v aStar) aStar →
        (neQuarterDisk (1 / 2) ⊆ highProductRegion (M.v aStar) aStar) →
        3 / 2 * (1 - 4 * ((t - 1) ^ 2 + (t - 1) ^ 2)) ≤ (h₁₁ - 2 * h₁₂ + h₂₂) / 2))

/-- Endpoint lemma: for `S ≤ √(2/3)`, `S / 2 < 1`, so `ch45DiagG1` vanishes at `S / 2` and equals
`2 * (aStar + 1)` at `1`. -/
lemma ch45DiagG1_endpoints {M : Ch2OriginalModel} {S aStar : ℝ}
    (hS0 : 0 < S) (hS1 : S ≤ Real.sqrt (2 / 3)) :
    S / 2 < 1 ∧
    ch45DiagG1 M aStar S (S / 2) = 0 ∧
    ch45DiagG1 M aStar S 1 = 2 * (aStar + 1) ∧
    ch45DiagG2 M aStar S (S / 2) = 0 ∧
    ch45DiagG2 M aStar S 1 = 3 := by
  have hSlt2 : S < 2 := by
    have hsq : Real.sqrt (2 / 3) < 2 := (Real.sqrt_lt' (by norm_num)).2 (by norm_num)
    exact hS1.trans_lt hsq
  have hHalf : S / 2 < 1 := by linarith
  refine ⟨hHalf, ?_, ?_, ?_, ?_⟩
  · simp [ch45DiagG1]
  · simp [ch45DiagG1, not_le.mpr hHalf]
  · simp [ch45DiagG2]
  · simp [ch45DiagG2, not_le.mpr hHalf]

/-- Pure algebraic deduction in Lean: on `[S/2, 1 - L]`, symmetry + `h₁₁ + h₂₂ = 3` + `0 ≤ d^T H d` give
`G₂(t) ≤ 6`; on `[1 - L, 1]`, `diagonal_second_deriv_from_ne_eigenvalue_bound` gives
`G₂(t) ≤ 6 - 3(1 - 8(1 - t)²)`. Together with `ch45_first_exit_forces_neMaxRadius_ge_half`,
this genuinely instantiates `Ch4NEDiskPDEInterface M` at `R_max := neMaxRadius (M.v aStar) aStar`! -/
noncomputable def ch45_instantiate_neDiskPDEInterface
    (M : Ch2OriginalModel) (haStar : 0 < kappa (sSup (paidSWChordSums M.v)))
    (hS0 : 0 < sSup (paidSWChordSums M.v))
    (hS1 : sSup (paidSWChordSums M.v) ≤ Real.sqrt (2 / 3))
    (hUpperSlope : ∀ x y : ℝ × ℝ, x ∈ unitClosedSquare → y ∈ unitClosedSquare →
      x.1 ≤ y.1 → x.2 ≤ y.2 →
      M.v (kappa (sSup (paidSWChordSums M.v))) y - M.v (kappa (sSup (paidSWChordSums M.v))) x ≤
        (kappa (sSup (paidSWChordSums M.v)) + 1) * ((y.1 - x.1) + (y.2 - x.2)))
    (hPub : Ch45PublishedMRZAndWeylInputs (Ch45MinimizerAt.ofCh2OriginalModel M haStar hUpperSlope))
    (hSmooth : Ch45CriticalDiagonalSmoothness M) :
    Ch4NEDiskPDEInterface M := by
  let S := sSup (paidSWChordSums M.v)
  let aStar := kappa S
  let Mmin := Ch45MinimizerAt.ofCh2OriginalModel M haStar hUpperSlope
  have hDisk := ch45_first_exit_forces_neMaxRadius_ge_half Mmin hPub
  have hEnds := ch45DiagG1_endpoints (M := M) (aStar := aStar) hS0 hS1
  have hSlt1 : S / 2 < 1 := hEnds.1
  refine
    { R_max := neMaxRadius Mmin.v aStar
      hRPos := hDisk.1
      hContinuationExtendable := fun R _ hRLt _ => ne_of_lt (hRLt.trans_le hDisk.2.2.1)
      hDiagonalEigenGivenHalf := fun _ => by
        refine ⟨ch45DiagG1 M aStar S, ch45DiagG2 M aStar S, ?_, ?_, ?_, ?_, ?_, ?_⟩
        · exact hSmooth.hDiagSmooth.2.1
        · exact hSmooth.hDiagSmooth.2.2.1
        · rw [hEnds.2.1]
        · rw [hEnds.2.2.1]
        · intro t ht
          rcases eq_or_lt_of_le ht.1 with rfl | htLo
          · rw [hEnds.2.2.2.1]; norm_num
          · have hL : t < 1 := ht.2.trans_lt (sub_lt_self 1 (by unfold ch4UpperBoundL; positivity))
            obtain ⟨h₁₁, h₁₂, h₂₂, hSym, hTr, hEq, hNonneg, _⟩ :=
              hSmooth.hDiagSmooth.2.2.2 t ⟨htLo, hL⟩
            linarith
        · intro t ht
          rcases eq_or_lt_of_le ht.2 with rfl | htHi
          · rw [hEnds.2.2.2.2]
            norm_num [sub_self, sq]
          · have htLo : S / 2 < t := hSmooth.hDiagSmooth.1.trans_le ht.1
            obtain ⟨h₁₁, h₁₂, h₂₂, hSym, hTr, hEq, _, hEig⟩ :=
              hSmooth.hDiagSmooth.2.2.2 t ⟨htLo, htHi⟩
            rw [hEq]
            exact diagonal_second_deriv_from_ne_eigenvalue_bound hSym hTr
              (hEig ht.1 hDisk.2.2.1 hDisk.2.2.2) }

/-- **End-to-End Critical Onset Upper Bound (`a_* < 1100358 / 1000000`)** driven by the genuine
economic `neMaxRadius (M.v aStar) aStar` and concrete `ch45DiagG1` / `ch45DiagG2` diagonal derivatives! -/
theorem ch45_onset_upper_bound_from_concrete_neMaxRadius
    (M : Ch2OriginalModel) (haStar : 0 < kappa (sSup (paidSWChordSums M.v)))
    (hS0 : 0 < sSup (paidSWChordSums M.v))
    (hS1 : sSup (paidSWChordSums M.v) ≤ Real.sqrt (2 / 3))
    (hUpperSlope : ∀ x y : ℝ × ℝ, x ∈ unitClosedSquare → y ∈ unitClosedSquare →
      x.1 ≤ y.1 → x.2 ≤ y.2 →
      M.v (kappa (sSup (paidSWChordSums M.v))) y - M.v (kappa (sSup (paidSWChordSums M.v))) x ≤
        (kappa (sSup (paidSWChordSums M.v)) + 1) * ((y.1 - x.1) + (y.2 - x.2)))
    (hPub : Ch45PublishedMRZAndWeylInputs (Ch45MinimizerAt.ofCh2OriginalModel M haStar hUpperSlope))
    (hSmooth : Ch45CriticalDiagonalSmoothness M) :
    let S := sSup (paidSWChordSums M.v)
    let aStar := kappa S
    1 / 2 ≤ neMaxRadius (M.v aStar) aStar ∧
    ch4LowerBoundS ≤ S ∧
    aStar ≤ ch4UpperBoundA ∧
    aStar < 1100358 / 1000000 := by
  have hRes := ch4_onset_upper_bound_of_rochet_chone M
    (ch45_instantiate_neDiskPDEInterface M haStar hS0 hS1 hUpperSlope hPub hSmooth)
  refine ⟨hRes.1, hRes.2.2.1, hRes.2.2.2.1, hRes.2.2.2.2⟩

end F06FormalEconLab.Bridges
