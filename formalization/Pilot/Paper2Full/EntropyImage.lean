import Pilot.Paper2Full.EntropyVariational

/-! Entropy contracts when ordered point lists are forgotten. -/
open MeasureTheory InformationTheory Real
open scoped ENNReal
noncomputable section
namespace Paper2.Rare
variable {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
variable {P Q : Measure X} [IsProbabilityMeasure P] [IsProbabilityMeasure Q]

theorem entropy_image {F : X → Y} (hf : Measurable F) :
    klDiv (P.map F) (Q.map F) ≤ klDiv P Q := by
  haveI : IsProbabilityMeasure (P.map F) := isProbabilityMeasure_map hf.aemeasurable
  haveI : IsProbabilityMeasure (Q.map F) := isProbabilityMeasure_map hf.aemeasurable
  by_contra! h
  obtain ⟨r,_,hr,hlt⟩ := ENNReal.lt_iff_exists_real_btwn.mp h
  obtain ⟨f,hm,hp,hq,he,ht⟩ := entropy_variational hlt
  have hi : Integrable (fun x => f (F x)) P :=
    (integrable_map_measure hm.aestronglyMeasurable hf.aemeasurable).mp hp
  have hj : Integrable (fun x => exp (f (F x))) Q :=
    (integrable_map_measure hm.exp.aestronglyMeasurable hf.aemeasurable).mp hq
  rw [integral_map hf.aemeasurable hm.aestronglyMeasurable] at ht
  rw [integral_map hf.aemeasurable hm.exp.aestronglyMeasurable] at he
  have hs := entropy_test hi hj
  rw [he,sub_self,sub_zero] at hs
  exact (not_le_of_gt hr) ((ENNReal.ofReal_le_ofReal ht.le).trans hs)

#print axioms entropy_image
end Paper2.Rare
end
