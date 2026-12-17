import Pilot.Paper2Full.RadialRateIntensity
import Pilot.Paper2Full.RadialProposalLimit

/-! At a fixed potential the expected insertion rate at zero is finite
and continuous on laws with respect to bounded continuous vague tests. -/
open Set MeasureTheory Filter Paper2.WindowGNZ Paper3.PoissonMarked
open scoped ENNReal Classical Topology
noncomputable section
namespace Paper2.Selection
set_option maxHeartbeats 1800000
variable {d : ℕ}

theorem origin_mean_finite (P : Measure (Measure (Space d))) [IsProbabilityMeasure P]
    {z : ℝ≥0∞} (hz : z ≠ ∞) (v : Space d → ℝ) :
    (∫⁻ ξ, originRate z v ξ ∂P) ≠ ∞ := by
  apply ne_top_of_le_ne_top hz
  exact (lintegral_mono (originRate_bound z v)).trans_eq (by rw [lintegral_const,measure_univ,mul_one])

theorem origin_mean_limit (P : ℕ → Measure (Measure (Space d))) [∀ n, IsProbabilityMeasure (P n)]
    (Q : Measure (Measure (Space d))) [IsProbabilityMeasure Q]
    (hw : ∀ F : Measure (Space d) → ℝ, Measurable F →
      Continuous (fun ξ : LocalConfig d => F ξ.val) → (∃ B, ∀ ξ, |F ξ| ≤ B) →
      Tendsto (fun n => ∫ ξ, F ξ ∂P n) atTop (𝓝 (∫ ξ, F ξ ∂Q)))
    {z : ℝ≥0∞} (hz : z ≠ ∞) {v : Space d → ℝ} (hv : Continuous v)
    (hs : HasCompactSupport v) (hn : ∀ y, 0 ≤ v y) :
    Tendsto (fun n => (∫⁻ ξ, originRate z v ξ ∂P n).toReal) atTop
      (𝓝 (∫⁻ ξ, originRate z v ξ ∂Q).toReal) := by
  have hc : Continuous (fun ξ : LocalConfig d => (originRate z v ξ.val).toReal) := by
    simp only [originRate,ENNReal.toReal_mul]
    exact continuous_const.mul (rateField_continuous hv hs hn 0)
  exact (ENNReal.tendsto_toReal (origin_mean_finite Q hz v)).comp
    (bounded_lintegral_limit P Q hw (originRate_measurable z hv) hc hz (originRate_bound z v))

#print axioms origin_mean_finite
#print axioms origin_mean_limit
end Paper2.Selection
end
