import Pilot.Paper3Full.PoissonProduct
import Mathlib.MeasureTheory.Measure.GiryMonad

/-! Forget ordering while retaining all occurrences. Compute the void law
of the resulting random measure directly on the finite Poisson sample. -/
open MeasureTheory Set Real Paper3.PoissonSample Paper3.PoissonSpatial Paper3.PoissonSweep
open scoped ENNReal NNReal
noncomputable section
namespace Paper2.Rare
variable {E : Type} [MeasurableSpace E] {A : Set E}

def batchCount (z : Batch E) : Measure E := Measure.sum fun i => Measure.dirac (z.2 i)

theorem batchCount_apply (z : Batch E) (ha : MeasurableSet A) :
    batchCount z A = ∑ i, A.indicator (fun _ => (1 : ℝ≥0∞)) (z.2 i) := by
  rw [batchCount,Measure.sum_apply _ ha,tsum_fintype]
  exact Finset.sum_congr rfl fun i _ => Measure.dirac_apply' _ ha

theorem batchCount_meas : Measurable (batchCount (E:=E)) := by
  apply Measure.measurable_of_measurable_coe
  intro A ha
  simp_rw [batchCount_apply _ ha]
  apply batch_meas
  intro n
  change Measurable (fun x : Fin n → E => ∑ i, A.indicator (fun _ => (1:ℝ≥0∞)) (x i))
  exact Finset.measurable_sum _ fun i _ => (measurable_const.indicator ha).comp (measurable_pi_apply i)

theorem batchCount_empty (z : Batch E) (ha : MeasurableSet A) :
    batchCount z A = 0 ↔ ∀ i, z.2 i ∉ A := by
  rw [batchCount,Measure.sum_apply _ ha,ENNReal.tsum_eq_zero]
  apply forall_congr'
  intro i
  by_cases hi : z.2 i ∈ A <;> simp [Measure.dirac_apply' _ ha,hi]

theorem empty_product (ha : MeasurableSet A) :
    {z : Batch E | batchCount z A = 0}.indicator (fun _ => (1:ℝ)) =
    batchProduct (Aᶜ.indicator (fun _ => (1:ℝ))) := by
  funext z
  by_cases hz : batchCount z A = 0
  · rw [indicator_of_mem (show z ∈ {z : Batch E | batchCount z A = 0} from hz)]
    exact (Finset.prod_eq_one (fun i _ => indicator_of_mem
      (show z.2 i ∈ Aᶜ from (batchCount_empty _ ha).mp hz i) (fun _ => (1:ℝ)))).symm
  · rw [indicator_of_not_mem (show z ∉ {z : Batch E | batchCount z A = 0} from hz)]
    rw [batchCount_empty _ ha] at hz
    push_neg at hz
    obtain ⟨i,hi⟩ := hz
    exact (Finset.prod_eq_zero (Finset.mem_univ i) (indicator_of_not_mem
      (show z.2 i ∉ Aᶜ from not_not.mpr hi) (fun _ => (1:ℝ)))).symm

theorem batch_void (μ : Measure E) [IsProbabilityMeasure μ] (s : ℝ≥0) (ha : MeasurableSet A) :
    law μ s {z | batchCount z A = 0} = ENNReal.ofReal (exp (-((s:ℝ)*μ.real A))) := by
  have hb : MeasurableSet {z : Batch E | batchCount z A = 0} :=
    ((Measure.measurable_coe ha).comp batchCount_meas) (measurableSet_singleton _)
  let f := Aᶜ.indicator (fun _ => (1:ℝ))
  have hm : Measurable f := measurable_const.indicator ha.compl
  have hq : ∀ x, f x ∈ Icc (0:ℝ) 1 := by
    intro x
    by_cases hx : x ∈ A <;> simp [f,hx]
  have he : (fun x => 1-f x) = A.indicator (fun _ => (1:ℝ)) := by
    funext x
    by_cases hx : x ∈ A <;> simp [f,hx]
  have ht := batch_expectation μ s hm hq
  rw [he,integral_indicator_const _ ha,smul_eq_mul,mul_one] at ht
  unfold f at ht
  rw [← empty_product ha,integral_indicator_const _ hb,smul_eq_mul,mul_one] at ht
  rw [← ht,measureReal_def,ENNReal.ofReal_toReal (measure_ne_top _ _)]

#print axioms batchCount
#print axioms batchCount_apply
#print axioms batchCount_meas
#print axioms batchCount_empty
#print axioms empty_product
#print axioms batch_void
end Paper2.Rare
end
