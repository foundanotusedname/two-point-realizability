import Pilot.Paper3Full.PoissonInsertion
import Pilot.Paper3Full.PoissonSample

/-! Single point insertion under the finite-window law itself. The test sees
an unordered multiset of all other points. Its value may be infinite. -/
open MeasureTheory ProbabilityTheory Paper3.PoissonSample Paper3.PoissonInsertion
open scoped ENNReal NNReal
noncomputable section
namespace Paper3.PoissonSpatial
variable {E : Type} [MeasurableSpace E]

theorem batch_meas {D : Type} [MeasurableSpace D] {f : Batch E → D}
    (h : ∀ n : ℕ, Measurable (fun x : Fin n → E => f ⟨n,x⟩)) : Measurable f := by
  rw [measurable_iff_comap_le]
  apply le_iInf
  intro n
  rw [← measurable_iff_le_map, measurable_iff_comap_le, MeasurableSpace.comap_comp]
  exact (h n).comap_le

variable (μ : Measure E) [IsProbabilityMeasure μ]
omit [IsProbabilityMeasure μ] in
theorem expectation (r : ℝ≥0) {f : Batch E → ℝ≥0∞}
    (h : ∀ n : ℕ, Measurable (fun x : Fin n → E => f ⟨n,x⟩)) :
    (∫⁻ z, f z ∂law μ r) = ∫⁻ n, ∫⁻ x, f ⟨n,x⟩ ∂iid μ n ∂poissonMeasure r := by
  rw [integrate μ r (batch_meas h),poisson_average]

variable (F : E → Multiset E → ℝ≥0∞)
theorem removed_meas (hF : ∀ n, Measurable (test F n)) (n : ℕ) :
    Measurable (sumRemoved F n) := by
  cases n with
  | zero => exact measurable_const
  | succ n =>
    apply Finset.measurable_sum
    intro i _
    have hm : Measurable (fun x : Fin (n+1) → E => (x i,rest i x)) := by
      exact (measurable_pi_apply i).prodMk (measurable_pi_lambda _ fun j =>
        measurable_pi_apply (i.succAbove j))
    exact (hF n).comp hm

theorem spatial_mecke (r : ℝ≥0) (hF : ∀ n, Measurable (test F n)) :
    (∫⁻ z, sumRemoved F z.1 z.2 ∂law μ r) =
      (r : ℝ≥0∞) * ∫⁻ a, ∫⁻ z, F a (cloud z.2) ∂law μ r ∂μ := by
  refine (expectation μ r (f:=fun z => sumRemoved F z.1 z.2) (removed_meas F hF)).trans ?_
  refine (mecke_one μ F r hF).trans ?_
  apply congrArg (fun z : ℝ≥0∞ => (r : ℝ≥0∞) * z)
  apply lintegral_congr
  intro a
  refine (expectation μ r (f:=fun z => F a (cloud z.2)) ?_).symm
  intro n
  have hm : Measurable (fun x : Fin n → E => (a,x)) := measurable_const.prodMk measurable_id
  exact (hF n).comp hm

#print axioms batch_meas
#print axioms expectation
#print axioms removed_meas
#print axioms spatial_mecke
end Paper3.PoissonSpatial
end
