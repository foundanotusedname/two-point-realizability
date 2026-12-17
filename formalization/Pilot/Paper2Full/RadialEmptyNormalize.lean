import Pilot.Paper2Full.RadialJanossy

/-! When two insertion laws have the same exterior marginal, compare
empty-window restrictions by testing the marginal with the reciprocal
partition function. The normalization uses no independence assumption. -/
open Set MeasureTheory Paper2.FiniteGNZ Paper2.WindowGNZ
open scoped Classical ENNReal
noncomputable section
namespace Paper2.Selection
set_option maxHeartbeats 1800000
variable {E : Type} [MeasurableSpace E]

theorem sector_zero_integral (P : Measure (Measure E)) {s : Set E} (hs : MeasurableSet s)
    (H : Measure E → ℝ≥0∞) :
    (∫⁻ ξ, sector s 0 H ξ ∂P) = ∫⁻ ξ in {η : Measure E | η s = 0}, H (ξ.restrict sᶜ) ∂P := by
  have he : MeasurableSet {η : Measure E | η s = 0} :=
    (Measure.measurable_coe hs) (measurableSet_singleton 0)
  rw [← lintegral_indicator he]
  apply lintegral_congr
  intro ξ
  rw [sector_origin hs H ξ]
  by_cases hx : ξ s = 0
  · rw [if_pos hx,indicator_of_mem (show ξ ∈ {η : Measure E | η s = 0} from hx)]
  · rw [if_neg hx,indicator_of_not_mem (show ξ ∉ {η : Measure E | η s = 0} from hx)]

theorem empty_normalization (P : Measure (Measure E)) {s : Set E} (hs : MeasurableSet s)
    {Z : Measure E → ℝ≥0∞} (hz : Measurable Z)
    (hpos : ∀ η, Z η ≠ 0) (hfin : ∀ η, Z η ≠ ∞)
    (hex : ∀ G : Measure E → ℝ≥0∞, Measurable G →
      (∫⁻ ξ, G (ξ.restrict sᶜ) ∂P) = ∫⁻ ξ in {η : Measure E | η s = 0},
        Z (ξ.restrict sᶜ) * G (ξ.restrict sᶜ) ∂P)
    {H : Measure E → ℝ≥0∞} (hh : Measurable H) :
    (∫⁻ ξ, sector s 0 H ξ ∂P) = ∫⁻ ξ, (Z (ξ.restrict sᶜ))⁻¹ * H (ξ.restrict sᶜ) ∂P := by
  rw [sector_zero_integral P hs,hex _ (hz.inv.mul hh)]
  apply lintegral_congr
  intro ξ
  rw [← mul_assoc,ENNReal.mul_inv_cancel (hpos _) (hfin _),one_mul]

#print axioms sector_zero_integral
#print axioms empty_normalization
end Paper2.Selection
end
