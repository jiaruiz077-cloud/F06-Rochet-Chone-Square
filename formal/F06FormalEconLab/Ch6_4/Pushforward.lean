import Mathlib.Basic.Real.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Function.AEEqOfIntegral
import Mathlib.Tactic.Linarith

namespace F06FormalEconLab.Ch6_4
open MeasureTheory

/-- Ch. 6.4 Lemma 6.4.5 / Milestone 2 core: pushforward zero on a fiber-constant density implies zero a.e. -/
theorem zeroPushforward_of_fiberConstantDensity
    {X P : Type*}
    [MeasurableSpace X] [MeasurableSpace P]
    (μ : Measure X) [IsFiniteMeasure μ]
    (F : X → P) (b : X → ℝ) (g : P → ℝ)
    (hF : Measurable F) (hMeasurableG : Measurable g)
    (hFactor : b =ᵐ[μ] fun x => g (F x))
    (hIntegrableG : Integrable g (Measure.map F μ))
    (hPush : ∀ s, MeasurableSet s →
      ∫ x in F ⁻¹' s, b x ∂μ = 0) :
    b =ᵐ[μ] 0 := by
  refine hFactor.trans ?_
  exact ae_of_ae_map (p := fun y => g y = 0) hF.aemeasurable
    (hIntegrableG.ae_eq_zero_of_forall_setIntegral_eq_zero fun s hs _ =>
      calc
        ∫ y in s, g y ∂(Measure.map F μ) = ∫ x in F ⁻¹' s, g (F x) ∂μ :=
          setIntegral_map hs hMeasurableG.stronglyMeasurable.aestronglyMeasurable
            hF.aemeasurable
        _ = ∫ x in F ⁻¹' s, b x ∂μ :=
          integral_congr_ae (ae_restrict_of_ae hFactor.symm)
        _ = 0 := hPush s hs)

/-- Ch. 6.4 Lemma 6.4.1b: zero supporting gradient at `x ∈ Ωbar` implies `u x = 0`. -/
theorem zeroUtility_of_zeroAllocation
    {Ωbar : Set (ℝ × ℝ)} {u : ℝ × ℝ → ℝ} {F : ℝ × ℝ → ℝ × ℝ}
    (hNonneg : ∀ y ∈ Ωbar, 0 ≤ u y)
    (hHasZero : ∃ z ∈ Ωbar, u z = 0)
    {x : ℝ × ℝ} (hx : x ∈ Ωbar)
    (hSubgradAtX : ∀ y ∈ Ωbar,
      u x + (F x).1 * (y.1 - x.1) + (F x).2 * (y.2 - x.2) ≤ u y)
    (hFx : F x = (0, 0)) :
    u x = 0 := by
  rcases hHasZero with ⟨z, hz, huz⟩
  exact le_antisymm (by simpa [hFx, huz] using hSubgradAtX z hz) (hNonneg x hx)

/-- Ch. 6.4 Lemma 6.4.5: on a fixed edge (`x · n = y · n`) and fiber (`F x = F y`), boundary flux `(F - id) · n` matches. -/
theorem edgeFlux_constant_on_fiber
    {F : ℝ × ℝ → ℝ × ℝ} {n x y : ℝ × ℝ}
    (hSameFiber : F x = F y)
    (hSameEdge : x.1 * n.1 + x.2 * n.2 = y.1 * n.1 + y.2 * n.2) :
    ((F x).1 - x.1) * n.1 + ((F x).2 - x.2) * n.2 =
      ((F y).1 - y.1) * n.1 + ((F y).2 - y.2) * n.2 := by
  rw [hSameFiber]
  linarith only [hSameEdge]

end F06FormalEconLab.Ch6_4
