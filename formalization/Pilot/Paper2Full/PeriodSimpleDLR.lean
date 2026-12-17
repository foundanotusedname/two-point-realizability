import Pilot.Paper2Full.PeriodPullResampling
import Pilot.Paper2Full.PeriodSimpleAction

/-! Move stationary ergodic raw Gibbs laws to a sample space of simple configurations. -/
open MeasureTheory Set Paper2.WindowGNZ Paper3.PoissonMarked
open scoped ENNReal
noncomputable section
namespace Paper2.Period
variable {d : ℕ}
set_option maxHeartbeats 2400000

theorem simple_space_dlr (P : Measure (Measure (Space d))) [IsProbabilityMeasure P]
    (hl : ∀ᵐ ξ ∂P, IsLocallyFiniteMeasure ξ)
    (hs : ∀ᵐ ξ ∂P, ∃ S : Set (Space d), S.Countable ∧ ξ = Measure.count.restrict S)
    (hp : ∀ w : Space d, P.map (fun ξ => ξ.map (fun y => w+y)) = P)
    (he : ∀ C : Set (Measure (Space d)), MeasurableSet C →
      (∀ w : Space d, (fun ξ : Measure (Space d) => ξ.map (fun y => w+y)) ⁻¹' C =ᵐ[P] C) →
      P C = 0 ∨ P Cᶜ = 0)
    {z : ℝ≥0∞} {U : Measure (Space d) → Space d → ℝ≥0∞} {K : Space d → Space d → ℝ≥0∞}
    (hd : ∀ s : Set (Space d), MeasurableSet s → Bornology.IsBounded s →
      Resamples P id s (volume.restrict s) z U K) :
    ∃ B : ProbabilityMeasure (SimpleSpace d), (B : Measure (SimpleSpace d)).map Subtype.val = P ∧
      (∀ x, MeasurePreserving (simpleShift x) (B : Measure (SimpleSpace d)) (B : Measure (SimpleSpace d))) ∧
      (∀ A : Set (SimpleSpace d), MeasurableSet A →
        (∀ x, simpleShift x ⁻¹' A =ᵐ[(B : Measure (SimpleSpace d))] A) →
        (B : Measure (SimpleSpace d)) A = 0 ∨ (B : Measure (SimpleSpace d)) Aᶜ = 0) ∧
      (∀ s : Set (Space d), MeasurableSet s → Bornology.IsBounded s →
        Resamples (B : Measure (SimpleSpace d)) (fun u => (coordinateConfig (simpleRead u)
          (simpleRead_finite u)).val) s (volume.restrict s) z U K) := by
  obtain ⟨J,hJ,heq⟩ := simple_space_section P hl hs
  let B : ProbabilityMeasure (SimpleSpace d) := ⟨P.map J,isProbabilityMeasure_map hJ.aemeasurable⟩
  have hb : (B : Measure (SimpleSpace d)).map Subtype.val = P := by
    change (P.map J).map Subtype.val = P
    rw [Measure.map_map measurable_subtype_coe hJ]
    exact (Measure.map_congr heq).trans Measure.map_id
  refine ⟨B,hb,simpleShift_preserving hb hp,simpleShift_ergodic hb he,?_⟩
  intro s hmeas hbound
  simp only [simpleRead_val]
  exact section_resamples measurable_subtype_coe hb (J:=J) rfl heq (hd s hmeas hbound)

#print axioms simple_space_dlr
end Paper2.Period
