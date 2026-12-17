import Pilot.Paper3Full.PoissonSweep
import Pilot.Paper3Full.PoissonRefresh

/-! Campbell-Mecke insertion on an infinite product of finite Poisson windows.
The argument is valid for any measurable observable of the entire remainder. -/
open MeasureTheory Paper3.PoissonRefresh Paper3.PoissonSample
open scoped ENNReal NNReal
noncomputable section
namespace Paper3.PoissonSweep

variable {E : Type} [MeasurableSpace E] [Nonempty E]
variable (μ : ℕ → Measure E) [∀ i, IsProbabilityMeasure (μ i)] (r : ℕ → ℝ≥0)

theorem window_mean {F : E → Table E → ℝ≥0∞} (hf : Measurable (Function.uncurry F)) (i : ℕ) :
    (∫⁻ ω, visit F i ω (ω i) ∂joint μ r) =
      (r i : ℝ≥0∞) * ∫⁻ a, ∫⁻ ω, F a ω ∂joint μ r ∂μ i := by
  refine (refresh_integral (windows μ r) i (visit_meas hf i)).trans ?_
  simp_rw [visit_update,insert_window μ r hf]
  rw [lintegral_const_mul' _ _ ENNReal.coe_ne_top]
  apply congrArg (fun x : ℝ≥0∞ => (r i : ℝ≥0∞) * x)
  let g : Table E → E → Batch E → ℝ≥0∞ := fun ω a z => F a (Function.update ω i z)
  have hg : Measurable (fun p : (Table E × E) × Batch E => g p.1.1 p.1.2 p.2) := by
    have h : Measurable (fun p : (Table E × E) × Batch E => Function.update p.1.1 i p.2) :=
      (change_meas i).comp ((measurable_fst.comp measurable_fst).prodMk measurable_snd)
    exact hf.comp ((measurable_snd.comp measurable_fst).prodMk h)
  have hm : Measurable (fun p : Table E × E => ∫⁻ z, g p.1 p.2 z ∂windows μ r i) :=
    hg.lintegral_prod_right'
  refine (lintegral_lintegral_swap (μ:=joint μ r) (ν:=μ i)
    (f:=fun ω a => ∫⁻ z, g ω a z ∂windows μ r i) hm.aemeasurable).trans ?_
  apply lintegral_congr
  intro a
  have ha : Measurable (F a) := hf.comp (measurable_const.prodMk measurable_id)
  exact (refresh_integral (windows μ r) i ha).symm

theorem mecke {ν : Measure E} (he : ν = Measure.sum (fun i => (r i : ℝ≥0∞) • μ i))
    {F : E → Table E → ℝ≥0∞} (hf : Measurable (Function.uncurry F)) :
    (∫⁻ ω, sweep F ω ∂joint μ r) = ∫⁻ a, ∫⁻ ω, F a ω ∂joint μ r ∂ν := by
  rw [he,lintegral_sum_measure]
  unfold sweep
  rw [lintegral_tsum (fun i => (visit_meas hf i).aemeasurable)]
  apply tsum_congr
  intro i
  rw [window_mean μ r hf,lintegral_smul_measure]
  rfl

#print axioms window_mean
#print axioms mecke
end Paper3.PoissonSweep
end
