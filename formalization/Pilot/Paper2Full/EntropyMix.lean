import Mathlib.MeasureTheory.Integral.Prod
import Pilot.Paper2Full.EntropyVariational

/-! A relative entropy bound for a mixture from its conditional costs.
The conditional laws are images of an auxiliary probability space. -/
open MeasureTheory InformationTheory Real Set
open scoped ENNReal
noncomputable section
namespace Paper2.Rare
variable {X Ω Ψ : Type} [MeasurableSpace X] [MeasurableSpace Ω] [MeasurableSpace Ψ]
variable {μ : Measure Ω} {ν : Measure Ψ} {Q : Measure X} [IsProbabilityMeasure μ]
    [IsProbabilityMeasure ν] [IsProbabilityMeasure Q]
set_option maxHeartbeats 500000

theorem entropy_mixture {F : Ω × Ψ → X} (hf : Measurable F)
    {cost : Ω → ℝ} (hc : Integrable cost μ) (hn : ∀ᵐ z ∂μ, 0 ≤ cost z)
    (h : ∀ᵐ z ∂μ, klDiv (ν.map (fun y => F (z,y))) Q ≤ ENNReal.ofReal (cost z)) :
    klDiv ((μ.prod ν).map F) Q ≤ ENNReal.ofReal (∫ z, cost z ∂μ) := by
  haveI : IsProbabilityMeasure ((μ.prod ν).map F) := isProbabilityMeasure_map hf.aemeasurable
  by_contra! hbad
  obtain ⟨f,hm,hp,hq,he,hr⟩ := entropy_variational hbad
  have hi : Integrable (fun z => f (F z)) (μ.prod ν) :=
    (integrable_map_measure hm.aestronglyMeasurable hf.aemeasurable).mp hp
  have ht : ∀ᵐ z ∂μ, (∫ y, f (F (z,y)) ∂ν) ≤ cost z := by
    filter_upwards [hi.prod_right_ae,h,hn] with z hz hb hz'
    have hg : Measurable (fun y => F (z,y)) := hf.comp (measurable_const.prodMk measurable_id)
    haveI : IsProbabilityMeasure (ν.map (fun y => F (z,y))) := isProbabilityMeasure_map hg.aemeasurable
    have hj : Integrable f (ν.map (fun y => F (z,y))) :=
      (integrable_map_measure hm.aestronglyMeasurable hg.aemeasurable).mpr hz
    have hl := (entropy_test hj hq).trans hb
    rw [he,sub_self,sub_zero,integral_map hg.aemeasurable hm.aestronglyMeasurable] at hl
    exact (ENNReal.ofReal_le_ofReal_iff hz').mp hl
  apply not_le_of_gt hr
  rw [integral_map hf.aemeasurable hm.aestronglyMeasurable,integral_prod _ hi]
  exact integral_mono_ae hi.integral_prod_left hc ht

#print axioms entropy_mixture
end Paper2.Rare
end
