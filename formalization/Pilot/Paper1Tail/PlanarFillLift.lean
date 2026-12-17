import Pilot.Paper1Tail.PlanarFillKernel

/-! Fubini for the extra randomness of the graph. This passes from the
conditional rounding and table selection laws to the actual count law
for a fixed geometry, including the almost sure integer restriction. -/
open MeasureTheory Finset Paper1Full.Resampling
noncomputable section
namespace Paper1Tail.PlanarFill
set_option maxHeartbeats 1600000
variable {X Ω : Type} [MeasurableSpace X] [MeasurableSpace Ω]
  {ν : Measure X} [IsProbabilityMeasure ν] {μ : Measure Ω} [IsProbabilityMeasure μ]
  {M N : X × Ω → ℝ} {φ R : ℝ} {n m : ℕ}

theorem feasible_set (n : ℕ) : MeasurableSet {y : ℝ | Feasible n y} := by
  have he : {y : ℝ | Feasible n y} = ⋃ k : ℕ, {y : ℝ | k ≤ n} ∩ {(k:ℝ)} := by
    ext y
    simp [Feasible]
  rw [he]
  exact MeasurableSet.iUnion fun k => (MeasurableSet.const _).inter (measurableSet_singleton _)

omit [IsProbabilityMeasure ν] in
theorem lift_valid (hm : Measurable M)
    (hf : ∀ᵐ x ∂ν, ∀ᵐ u ∂μ, Feasible n (M (x,u)) ∧ |M (x,u) - φ*n| ≤ R) :
    ∀ᵐ z ∂ν.prod μ, Feasible n (M z) ∧ |M z - φ*n| ≤ R := by
  apply (Measure.ae_prod_iff_ae_ae ?_).mpr hf
  exact (hm (feasible_set n)).inter (measurableSet_le (continuous_abs.measurable.comp (hm.sub measurable_const)) measurable_const)

theorem lift_mean (hm : Measurable M) (hf : ∀ᵐ z ∂ν.prod μ, Feasible n (M z))
    (hz : ∀ᵐ x ∂ν, (∫ u, M (x,u) - φ*n ∂μ) = 0) :
    (∫ z, M z - φ*n ∂ν.prod μ) = 0 := by
  have hi : Integrable (fun z => M z - φ*n) (ν.prod μ) :=
    (count_int hm hf).sub (integrable_const _)
  rw [integral_prod _ hi]
  exact integral_eq_zero_of_ae hz

theorem lift_cross (hm : Measurable M) (hn : Measurable N)
    (hf : ∀ᵐ z ∂ν.prod μ, |M z - φ*n| ≤ R) (hg : ∀ᵐ z ∂ν.prod μ, |N z - φ*m| ≤ R)
    {C : X → ℝ} (hc : ∀ᵐ x ∂ν, (∫ u, (M (x,u) - φ*n)*(N (x,u) - φ*m) ∂μ) = C x) :
    (∫ z, (M z - φ*n)*(N z - φ*m) ∂ν.prod μ) = (∫ x, C x ∂ν) ∧ Integrable C ν := by
  have hi : Integrable (fun z => (M z - φ*n)*(N z - φ*m)) (ν.prod μ) := by
    apply (integrable_const (R*R)).mono'
      ((hm.sub measurable_const).mul (hn.sub measurable_const)).aestronglyMeasurable
    filter_upwards [hf,hg] with u hu hv
    rw [Real.norm_eq_abs,abs_mul]
    exact mul_le_mul hu hv (abs_nonneg _) ((abs_nonneg _).trans hu)
  rw [integral_prod _ hi]
  exact ⟨integral_congr_ae hc,hi.integral_prod_left.congr hc⟩

#print axioms feasible_set
#print axioms lift_valid
#print axioms lift_mean
#print axioms lift_cross
end Paper1Tail.PlanarFill
end
