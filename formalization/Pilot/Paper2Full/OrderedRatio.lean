import Pilot.Paper2Full.PoissonCountRatio
import Pilot.Paper2Full.LocationRatio

/-! Density change for the random count and the list of locations together. -/
open MeasureTheory Real Paper3.PoissonSample Set
open scoped ENNReal NNReal
noncomputable section
namespace Paper2.Rare
variable {E : Type} [MeasurableSpace E] {μ ν : Measure E} [IsProbabilityMeasure μ]
    [IsProbabilityMeasure ν] {s t : ℝ≥0} {g : E → ℝ}

def batchLog (s t : ℝ≥0) (g : E → ℝ) (z : Batch E) :=
  countLog s t z.1 + ∑ i, g (z.2 i)

theorem batchLog_meas (hg : Measurable g) (s t : ℝ≥0) : Measurable (batchLog s t g) := by
  rw [measurable_iff_comap_le]
  apply le_iInf
  intro n
  rw [← measurable_iff_le_map,measurable_iff_comap_le,MeasurableSpace.comap_comp]
  exact (show Measurable (fun x : Fin n → E => countLog s t n + ∑ i, g (x i)) from
    measurable_const.add (Finset.measurable_sum _ (fun i _ => hg.comp (measurable_pi_apply i)))).comap_le

theorem ordered_change (hs : 0 < s) (ht : 0 < t) (hg : Measurable g)
    (hh : ν = μ.withDensity (fun x => ENNReal.ofReal (exp (g x)))) :
    law ν s = (law μ t).withDensity (fun z => ENNReal.ofReal (exp (batchLog s t g z))) := by
  have hf := (batchLog_meas hg s t).exp.ennreal_ofReal
  ext A ha
  rw [apply_law ν s ha,withDensity_apply _ ha,← lintegral_indicator ha,integrate μ t (hf.indicator ha)]
  apply tsum_congr
  intro n
  let U := (fun x : Fin n → E => (⟨n,x⟩ : Batch E)) ⁻¹' A
  have hu : MeasurableSet U := include_meas n ha
  let G := fun x : Fin n → E => ∏ i, ENNReal.ofReal (exp (g (x i)))
  have he : (fun x : Fin n → E => A.indicator (fun z => ENNReal.ofReal (exp (batchLog s t g z)))
      (⟨n,x⟩ : Batch E)) = fun x => ENNReal.ofReal (exp (countLog s t n)) * U.indicator G x := by
    funext x
    by_cases hx : (⟨n,x⟩ : Batch E) ∈ A
    · rw [indicator_of_mem hx,indicator_of_mem (show x ∈ U from hx)]
      simp only [batchLog,exp_add,exp_sum,ENNReal.ofReal_mul (exp_pos _).le,
        ENNReal.ofReal_prod_of_nonneg (fun i _ => (exp_pos _).le),G]
    · simp [U,hx]
  change _ * (Measure.pi (fun _ : Fin n => ν)) U = _
  rw [he,lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,lintegral_indicator hu,
    location_ratio n hg.exp.ennreal_ofReal hh,withDensity_apply _ hu,count_mass hs ht,mul_assoc]

#print axioms batchLog
#print axioms batchLog_meas
#print axioms ordered_change
end Paper2.Rare
end
