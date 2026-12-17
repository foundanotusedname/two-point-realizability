import Pilot.Paper2Full.TargetKernel

/-! Quantitative bounds from the essential supremum error in the pair density. -/
open MeasureTheory Paper3.PoissonMarked Paper2.PairProcess
open scoped ENNReal
noncomputable section
namespace Paper2.WindowGNZ
variable {d : ℕ} {k g : Space d → ℝ} {α ρ δ : ℝ}

theorem near_target_bounds (hr : 0 < ρ) (ha : 0 < α) (hs : Continuous k)
    (hc : HasCompactSupport k) (hn : ∀ x, 0 ≤ k x) (hd : δ ≤ 1/2)
    (he : ∀ᵐ u ∂volume, |g u - (1+α*targetKernel k u)| ≤ δ) :
    ∃ c C : ℝ≥0∞, c ≠ 0 ∧ C ≠ ∞ ∧
      ∀ᵐ u ∂volume, c ≤ ENNReal.ofReal (ρ^2*g u) ∧ ENNReal.ofReal (ρ^2*g u) ≤ C := by
  obtain ⟨B,_,hb⟩ := targetKernel_bounded hs hc
  refine ⟨ENNReal.ofReal (ρ^2*(1/2)), ENNReal.ofReal (ρ^2*(2+α*B)),
    (ENNReal.ofReal_pos.mpr (by positivity)).ne', ENNReal.ofReal_ne_top, ?_⟩
  filter_upwards [he] with u hu
  obtain ⟨h1,h2⟩ := abs_le.mp hu
  constructor
  · apply ENNReal.ofReal_le_ofReal
    apply mul_le_mul_of_nonneg_left _ (sq_nonneg ρ)
    linarith [mul_nonneg ha.le (targetKernel_nonneg hn u)]
  · apply ENNReal.ofReal_le_ofReal
    apply mul_le_mul_of_nonneg_left _ (sq_nonneg ρ)
    linarith [mul_le_mul_of_nonneg_left ((le_abs_self _).trans (hb u)) ha.le]

theorem kernel_integrable_mul {v : Space d → ℝ} (hv : Integrable v)
    (hs : Continuous k) (hc : HasCompactSupport k) :
    Integrable (fun u => v u * targetKernel k u) := by
  obtain ⟨B,_,hb⟩ := targetKernel_bounded hs hc
  apply (hv.norm.mul_const B).mono' (hv.aestronglyMeasurable.mul
    (targetKernel_continuous hs hc).aestronglyMeasurable)
  exact ae_of_all _ fun u => by
    rw [Pi.mul_apply, norm_mul, Real.norm_eq_abs (targetKernel k u)]
    exact mul_le_mul_of_nonneg_left (hb u) (norm_nonneg _)

#print axioms near_target_bounds
#print axioms kernel_integrable_mul
end Paper2.WindowGNZ
end
