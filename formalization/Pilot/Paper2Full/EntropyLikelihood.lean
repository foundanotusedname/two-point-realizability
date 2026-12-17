import Pilot.Paper2Full.EntropyImage

/-! An exponential likelihood on the ordered law gives an entropy bound
on every measurable observation, without any injectivity requirement. -/
open MeasureTheory InformationTheory Real Set
open scoped ENNReal
noncomputable section
namespace Paper2.Rare
variable {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
variable {P Q : Measure X} [IsProbabilityMeasure P] [IsProbabilityMeasure Q]

theorem entropy_likelihood {f : X → ℝ} (hm : Measurable f) (hi : Integrable f P)
    (hp : P = Q.withDensity (fun x => ENNReal.ofReal (exp (f x)))) :
    klDiv P Q = ENNReal.ofReal (∫ x, f x ∂P) := by
  have ha : P ≪ Q := by rw [hp]; exact withDensity_absolutelyContinuous Q _
  have hd : P.rnDeriv Q =ᵐ[Q] fun x => ENNReal.ofReal (exp (f x)) := by
    rw [hp]
    exact Measure.rnDeriv_withDensity Q hm.exp.ennreal_ofReal
  have hl : llr P Q =ᵐ[P] f := by
    filter_upwards [ha.ae_le hd] with x hx
    rw [llr_def]
    change log (P.rnDeriv Q x).toReal = f x
    rw [hx,ENNReal.toReal_ofReal (exp_pos _).le,log_exp]
  rw [klDiv_of_ac_of_integrable ha (hi.congr hl.symm),integral_congr_ae hl,
    show Q.real univ = 1 by simp,show P.real univ = 1 by simp,add_sub_cancel_right]

theorem entropy_observation {f : X → ℝ} {F : X → Y} (hm : Measurable f) (hi : Integrable f P)
    (hp : P = Q.withDensity (fun x => ENNReal.ofReal (exp (f x)))) (hf : Measurable F) :
    klDiv (P.map F) (Q.map F) ≤ ENNReal.ofReal (∫ x, f x ∂P) :=
  (entropy_image hf).trans_eq (entropy_likelihood hm hi hp)

#print axioms entropy_likelihood
#print axioms entropy_observation
end Paper2.Rare
end
