import Pilot.Paper2Full.PeriodObservationLaw

/-!
# Equality of the localized laws from bounded continuous tests

Countably many Laplace coordinates induce the configuration topology.
Push the laws to the compact metrizable cube, use uniqueness there and
pull the equality back on the open sets of the configuration space.
-/
open Set MeasureTheory Filter Topology Paper2.WindowGNZ Paper3.PoissonMarked
noncomputable section
namespace Paper2.Period
set_option maxHeartbeats 3000000
variable {d : ℕ} [MeasurableSpace (LocalConfig d)] [BorelSpace (LocalConfig d)]

theorem local_law_equal {P Q : Measure (LocalConfig d)} [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
    (h : ∀ F : LocalConfig d → ℝ, Continuous F → (∃ B, ∀ ξ, |F ξ| ≤ B) →
      (∫ ξ, F ξ ∂P) = ∫ ξ, F ξ ∂Q) : P = Q := by
  obtain ⟨_,e,_,_,he⟩ := laplace_inducing d
  have hm := he.continuous.measurable
  have heq : P.map e = Q.map e := by
    apply ext_of_forall_integral_eq_of_IsFiniteMeasure
    intro f
    rw [integral_map hm.aemeasurable f.continuous.measurable.aestronglyMeasurable,
      integral_map hm.aemeasurable f.continuous.measurable.aestronglyMeasurable]
    apply h (fun ξ => f (e ξ)) (f.continuous.comp he.continuous)
    exact ⟨‖f‖,fun ξ => by rw [← Real.norm_eq_abs]; exact f.norm_coe_le_norm _⟩
  refine ext_of_generate_finite {s : Set (LocalConfig d) | IsOpen s}
    BorelSpace.measurable_eq isPiSystem_isOpen ?_ ?_
  · intro U hU
    obtain ⟨V,hV,rfl⟩ := he.isOpen_iff.mp hU
    rw [← Measure.map_apply hm hV.measurableSet,← Measure.map_apply hm hV.measurableSet,heq]
  · simp

theorem raw_local_law_equal {P Q : Measure (Measure (Space d))}
    [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
    (h : ∀ F : Measure (Space d) → ℝ, Measurable F →
      Continuous (fun ξ : LocalConfig d => F ξ.val) → (∃ B, ∀ ξ, |F ξ| ≤ B) →
      (∫ ξ, F ξ ∂P) = ∫ ξ, F ξ ∂Q) : P.map localize = Q.map localize := by
  haveI := isProbabilityMeasure_map (measurable_localize (d := d)).aemeasurable (μ := P)
  haveI := isProbabilityMeasure_map (measurable_localize (d := d)).aemeasurable (μ := Q)
  apply local_law_equal
  rintro F hf ⟨B,hB⟩
  have hm := measurable_localize (d := d)
  rw [integral_map hm.aemeasurable hf.measurable.aestronglyMeasurable,
    integral_map hm.aemeasurable hf.measurable.aestronglyMeasurable]
  refine h (fun ξ => F (localize ξ)) (hf.measurable.comp hm) ?_ ⟨B,fun _ => hB _⟩
  simp only [localize_config]
  exact hf

theorem translated_configuration_law {P : Measure (Measure (Space d))} [IsProbabilityMeasure P]
    (h : ∀ F : Measure (Space d) → ℝ, Measurable F →
      Continuous (fun ξ : LocalConfig d => F ξ.val) → (∃ B, ∀ ξ, |F ξ| ≤ B) →
      ∀ w : Space d, (∫ ξ, F (ξ.map (fun z => w+z)) ∂P) = ∫ ξ, F ξ ∂P) (w : Space d) :
    P.map (fun ξ => localize (ξ.map (fun z => w+z))) = P.map localize := by
  let R (ξ : Measure (Space d)) := ξ.map (fun z => w+z)
  have hm : Measurable R := Measure.measurable_map _ (measurable_const.add measurable_id)
  haveI := isProbabilityMeasure_map hm.aemeasurable (μ := P)
  change P.map (localize ∘ R) = _
  rw [← Measure.map_map measurable_localize hm]
  apply raw_local_law_equal
  intro F hf hc hb
  rw [integral_map hm.aemeasurable hf.aestronglyMeasurable]
  exact h F hf hc hb w

#print axioms local_law_equal
#print axioms raw_local_law_equal
#print axioms translated_configuration_law
end Paper2.Period
