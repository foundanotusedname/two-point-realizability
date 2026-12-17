import Pilot.Paper2Full.PeriodStationaryExtreme
import Pilot.Paper2Full.RadialStationaryClass

/-! Extremality among stationary infinite-volume states at the chosen activity and potential. -/
open Set MeasureTheory Paper2.Selection Paper2.WindowGNZ Paper3.PoissonMarked
open scoped ENNReal
noncomputable section
namespace Paper2.Period
variable {d : ℕ} {z : ℝ≥0∞} {w : Space d → ℝ} {P : Measure (Measure (Space d))}

theorem stationary_dlr_extreme (hp : IsProbabilityMeasure P)
    (hl : ∀ᵐ ξ ∂P, IsLocallyFiniteMeasure ξ)
    (ht : ∀ v : Space d, P.map (fun ξ => ξ.map (fun y => v+y)) = P)
    (he : ∀ A : Set (Measure (Space d)), MeasurableSet A →
      (∀ v : Space d, (fun ξ : Measure (Space d) => ξ.map (fun y => v+y)) ⁻¹' A =ᵐ[P] A) →
      P A = 0 ∨ P Aᶜ = 0)
    (hd : ∀ s : Set (Space d), MeasurableSet s → Bornology.IsBounded s →
      Resamples P id s (volume.restrict s) z (rateField w) (repulsion w)) :
    P ∈ extremePoints ℝ≥0∞ (stationaryFamily z w) := by
  letI : IsProbabilityMeasure P := hp
  refine stationary_family_extreme (fun v : Space d => fun ξ => ξ.map (fun y => v+y))
    (stationaryFamily z w) ⟨hp,hl,ht,hd⟩ ?_ he
  intro μ hμ
  exact ⟨hμ.1,fun x => ⟨Measure.measurable_map _ (measurable_const.add measurable_id),hμ.2.2.1 x⟩⟩

#print axioms stationary_dlr_extreme
end Paper2.Period
