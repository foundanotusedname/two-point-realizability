import Pilot.Paper3Full.PoissonSample

/-! Likelihood ratio for changing the Poisson mean, including the empty sample. -/
open MeasureTheory ProbabilityTheory Real Paper3.PoissonSample
open scoped ENNReal NNReal
noncomputable section
namespace Paper2.Rare

def countLog (s t : ℝ≥0) (n : ℕ) : ℝ := (t:ℝ) - s + n * log ((s:ℝ)/t)

theorem count_mass_real {s t : ℝ≥0} (hs : 0 < s) (ht : 0 < t) (n : ℕ) :
    poissonPMFReal s n = poissonPMFReal t n * exp (countLog s t n) := by
  have hs' : (0:ℝ) < s := hs
  have ht' : (0:ℝ) < t := ht
  unfold countLog poissonPMFReal
  rw [exp_add,exp_nat_mul,exp_log (div_pos hs' ht'),div_pow,
    show exp ((t:ℝ) - s) = exp (-(s:ℝ)) / exp (-(t:ℝ)) by
      rw [← exp_sub]; congr 1; ring]
  have hu := (exp_pos (-(t:ℝ))).ne'
  field_simp
  ring

theorem count_mass {s t : ℝ≥0} (hs : 0 < s) (ht : 0 < t) (n : ℕ) :
    poissonPMF s n = poissonPMF t n * ENNReal.ofReal (exp (countLog s t n)) := by
  change ENNReal.ofReal (poissonPMFReal s n) = ENNReal.ofReal (poissonPMFReal t n) * _
  rw [count_mass_real hs ht,ENNReal.ofReal_mul poissonPMFReal_nonneg]

theorem ordered_count_change {E : Type} [MeasurableSpace E] (μ : Measure E)
    {s t : ℝ≥0} (hs : 0 < s) (ht : 0 < t) :
    law μ s = (law μ t).withDensity (fun z => ENNReal.ofReal (exp (countLog s t z.1))) := by
  have hm : Measurable (fun z : Batch E => z.1) := by
    rw [measurable_iff_comap_le]
    apply le_iInf
    intro n
    rw [← measurable_iff_le_map,measurable_iff_comap_le,MeasurableSpace.comap_comp]
    exact (measurable_const (a:=n)).comap_le
  have hf : Measurable (fun z : Batch E => ENNReal.ofReal (exp (countLog s t z.1))) :=
    ((measurable_of_countable (countLog s t)).comp hm).exp.ennreal_ofReal
  ext A ha
  rw [apply_law μ s ha,withDensity_apply _ ha,← lintegral_indicator ha,integrate μ t (hf.indicator ha)]
  apply tsum_congr
  intro n
  let U := (fun x : Fin n → E => (⟨n,x⟩ : Batch E)) ⁻¹' A
  have hu : MeasurableSet U := include_meas n ha
  have he : (fun x : Fin n → E => A.indicator (fun z => ENNReal.ofReal (exp (countLog s t z.1)))
      (⟨n,x⟩ : Batch E)) = U.indicator (fun _ => ENNReal.ofReal (exp (countLog s t n))) := by
    funext x
    by_cases hx : (⟨n,x⟩ : Batch E) ∈ A <;> simp [U,hx]
  rw [he,lintegral_indicator hu,setLIntegral_const,count_mass hs ht,mul_assoc]

#print axioms countLog
#print axioms count_mass_real
#print axioms count_mass
#print axioms ordered_count_change
end Paper2.Rare
end
