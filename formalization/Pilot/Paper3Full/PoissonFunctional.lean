import Pilot.Paper3Full.PoissonProduct

/-! Generating functional of a sigma-finite Poisson table, obtained by
integrating over the first n windows and then passing to the limit. -/
open MeasureTheory Paper3.PoissonSample Filter
open scoped ENNReal NNReal Topology
noncomputable section
namespace Paper3.PoissonSweep
variable {E : Type} [MeasurableSpace E]

theorem finite_expectation (μ : ℕ → Measure E) [∀ i, IsProbabilityMeasure (μ i)] (r : ℕ → ℝ≥0)
    {f : E → ℝ} (hf : Measurable f) (hb : ∀ a, f a ∈ Set.Icc 0 1) (n : ℕ) :
    (∫ ω, partialProduct f n ω ∂joint μ r) =
    Real.exp (-(∑ i ∈ Finset.range n, (r i:ℝ) * ∫ x, 1 - f x ∂μ i)) := by
  let S := Finset.range n
  let g (x : S → Batch E) := ∏ i : S, batchProduct f (x i)
  have hg : Measurable g := Finset.measurable_prod _ fun i _ =>
    (batchProduct_meas hf).comp (measurable_pi_apply i)
  have he (ω : Table E) : partialProduct f n ω = g (S.restrict ω) := by
    exact (Finset.prod_attach S (fun i => batchProduct f (ω i))).symm
  simp_rw [he]
  have hp : (∫ x, g x ∂Measure.pi (fun i : S => windows μ r i)) =
      ∏ i : S, ∫ z, batchProduct f z ∂windows μ r i := by
    exact @integral_fintype_prod_eq_prod ℝ _ S _ (fun _ => Batch E) (fun _ => batchProduct f)
      (fun i => ⟨windows μ r i⟩) (fun i => inferInstanceAs (SigmaFinite (windows μ r i)))
  unfold joint
  rw [integral_restrict_infinitePi (windows μ r) (s:=S) (f:=g) hg.aestronglyMeasurable,hp]
  unfold windows
  simp_rw [batch_expectation _ _ hf hb]
  rw [← Finset.sum_neg_distrib,Real.exp_sum]
  exact Finset.prod_attach S (fun i => Real.exp (-((r i:ℝ) * ∫ x, 1 - f x ∂μ i)))

theorem product_functional (ν : Measure E) [Nonempty E] [SigmaFinite ν]
    {f : E → ℝ} (hf : Measurable f) (hb : ∀ a, f a ∈ Set.Icc 0 1)
    (hi : Integrable (fun x => 1 - f x) ν) :
    (∫ ω, tableProduct f ω ∂processLaw ν) = Real.exp (-(∫ x, 1 - f x ∂ν)) := by
  have hi' := hi
  rw [PoissonPartition.sum_law ν] at hi'
  have hs := hasSum_integral_measure hi'
  rw [← PoissonPartition.sum_law ν] at hs
  simp only [integral_smul_measure,ENNReal.coe_toReal,smul_eq_mul] at hs
  have hl := hs.tendsto_sum_nat.neg.rexp
  have hd : Tendsto (fun n => ∫ ω, partialProduct f n ω ∂processLaw ν) atTop
      (𝓝 (∫ ω, tableProduct f ω ∂processLaw ν)) := by
    refine tendsto_integral_of_dominated_convergence (fun _ => (1:ℝ))
      (fun n => (partialProduct_meas hf n).aestronglyMeasurable) (integrable_const _) ?_
      (ae_of_all _ (partialProduct_limit hb))
    · intro n
      filter_upwards with ω
      rw [Real.norm_eq_abs,abs_of_nonneg (partialProduct_mem hb n ω).1]
      exact (partialProduct_mem hb n ω).2
  unfold processLaw at hd
  simp_rw [finite_expectation _ _ hf hb] at hd
  exact tendsto_nhds_unique hd hl

#print axioms finite_expectation
#print axioms product_functional
end Paper3.PoissonSweep
end
