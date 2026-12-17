import Pilot.Paper3Full.PoissonGlobalPair

/-! Product tests of a Poisson proposal table. The product on an individual
window is evaluated on the actual sample, including the empty batch. -/
open MeasureTheory ProbabilityTheory Paper3.PoissonSample Paper3.PoissonSpatial
open scoped ENNReal NNReal Topology
noncomputable section
namespace Paper3.PoissonSweep
variable {E : Type} [MeasurableSpace E]

def batchProduct (f : E → ℝ) (z : Batch E) : ℝ := ∏ j : Fin z.1, f (z.2 j)

omit [MeasurableSpace E] in
theorem batchProduct_mem {f : E → ℝ} (hb : ∀ a, f a ∈ Set.Icc 0 1) (z : Batch E) :
    batchProduct f z ∈ Set.Icc 0 1 :=
  ⟨Finset.prod_nonneg (fun j _ => (hb (z.2 j)).1),
    Finset.prod_le_one (fun j _ => (hb (z.2 j)).1) (fun j _ => (hb (z.2 j)).2)⟩

theorem batchProduct_meas {f : E → ℝ} (hf : Measurable f) : Measurable (batchProduct f) := by
  apply batch_meas
  intro n
  change Measurable (fun x : Fin n → E => ∏ j, f (x j))
  exact Finset.measurable_prod _ fun j _ => hf.comp (measurable_pi_apply j)

theorem batch_expectation (μ : Measure E) [IsProbabilityMeasure μ] (r : ℝ≥0)
    {f : E → ℝ} (hf : Measurable f) (hb : ∀ a, f a ∈ Set.Icc 0 1) :
    (∫ z, batchProduct f z ∂law μ r) = Real.exp (-((r:ℝ) * ∫ x, 1 - f x ∂μ)) := by
  have hm := batchProduct_meas hf
  have hi := PoissonWindow.int_probability (law μ r) hm (batchProduct_mem hb)
  have hq (n : ℕ) : (∫ x : Fin n → E, ∏ j, f (x j) ∂Measure.pi (fun _ => μ)) ∈ Set.Icc 0 1 := by
    let g := fun x : Fin n → E => batchProduct f ⟨n,x⟩
    have hg : Measurable g := hm.comp (include_meas n)
    have ig := PoissonWindow.int_probability (Measure.pi (fun _ : Fin n => μ)) hg
      (fun x => batchProduct_mem hb ⟨n,x⟩)
    refine ⟨integral_nonneg (fun x => (batchProduct_mem hb ⟨n,x⟩).1),?_⟩
    simpa using integral_mono ig (integrable_const (1:ℝ)) (fun x => (batchProduct_mem hb ⟨n,x⟩).2)
  have hx : -((r:ℝ) * ∫ x, 1 - f x ∂μ) = (r:ℝ) * ((∫ x, f x ∂μ) - 1) := by
    rw [integral_sub (integrable_const _) (PoissonWindow.int_probability μ hf hb)]
    simp
    ring
  rw [hx,← PoissonWindow.pgfl_eq μ r f hb]
  unfold PoissonWindow.pgfl
  have hq' := PoissonWindow.int_probability (poissonMeasure r) (measurable_of_countable _) hq
  unfold poissonMeasure
  unfold law at hi ⊢
  rw [integral_sum_measure hi,PMF.integral_eq_tsum (poissonPMF r) _ hq']
  apply tsum_congr
  intro n
  rw [integral_smul_measure,integral_map (include_meas (E:=E) n).aemeasurable hm.aestronglyMeasurable]
  rfl

def partialProduct (f : E → ℝ) (n : ℕ) (ω : Table E) : ℝ :=
  ∏ i ∈ Finset.range n, batchProduct f (ω i)

def tableProduct (f : E → ℝ) (ω : Table E) : ℝ := ⨅ n : ℕ, partialProduct f n ω

theorem partialProduct_meas {f : E → ℝ} (hf : Measurable f) (n : ℕ) :
    Measurable (partialProduct f n) := by
  unfold partialProduct
  exact Finset.measurable_prod _ fun i _ => (batchProduct_meas hf).comp (measurable_pi_apply i)

theorem tableProduct_meas {f : E → ℝ} (hf : Measurable f) : Measurable (tableProduct f) :=
  .iInf (partialProduct_meas hf)

omit [MeasurableSpace E] in
theorem partialProduct_mem {f : E → ℝ} (hb : ∀ a, f a ∈ Set.Icc 0 1) (n : ℕ) (ω : Table E) :
    partialProduct f n ω ∈ Set.Icc 0 1 :=
  ⟨Finset.prod_nonneg (fun i _ => (batchProduct_mem hb (ω i)).1),
    Finset.prod_le_one (fun i _ => (batchProduct_mem hb (ω i)).1)
      (fun i _ => (batchProduct_mem hb (ω i)).2)⟩

omit [MeasurableSpace E] in
theorem partialProduct_limit {f : E → ℝ} (hb : ∀ a, f a ∈ Set.Icc 0 1) (ω : Table E) :
    Filter.Tendsto (fun n => partialProduct f n ω) Filter.atTop (𝓝 (tableProduct f ω)) := by
  apply tendsto_atTop_ciInf
  · apply antitone_nat_of_succ_le
    intro n
    unfold partialProduct
    rw [Finset.prod_range_succ]
    exact mul_le_of_le_one_right (partialProduct_mem hb n ω).1 (batchProduct_mem hb (ω n)).2
  · exact ⟨0,by rintro _ ⟨n,rfl⟩; exact (partialProduct_mem hb n ω).1⟩

#print axioms batchProduct_mem
#print axioms batchProduct_meas
#print axioms batch_expectation
#print axioms partialProduct_meas
#print axioms tableProduct_meas
#print axioms partialProduct_mem
#print axioms partialProduct_limit
end Paper3.PoissonSweep
end
