import Pilot.Paper2Full.PeriodFourthTail

/-!
# Passing from bounded truncations to the original expectations

The fourth-moment bound applies to each approximating law at a fixed
observation window. No fourth moment is required of the target law.
-/

open Set MeasureTheory Filter Topology
noncomputable section
namespace Paper2.Period

set_option maxHeartbeats 1800000
variable {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω}
  {Ξ : ℕ → Type} [∀ n, MeasurableSpace (Ξ n)]

theorem untruncate_quadratic (P : ∀ n, Measure (Ξ n)) [∀ n, IsProbabilityMeasure (P n)]
    (F N : ∀ n, Ξ n → ℝ) {f : Ω → ℝ} (hf : Integrable f μ)
    (hi : ∀ n, Integrable (F n) (P n))
    (h4 : ∀ n, Integrable (fun x => N n x ^ 4) (P n))
    {C B : ℝ} (hb : ∀ n, ∀ᵐ x ∂P n, |F n x| ≤ C * N n x ^ 2)
    (hB : ∀ n, (∫ x, N n x ^ 4 ∂P n) ≤ B)
    (ht : ∀ R : ℝ, 0 < R → Tendsto (fun n => ∫ z, truncateValue R (F n z) ∂P n)
      atTop (𝓝 (∫ z, truncateValue R (f z) ∂μ))) :
    Tendsto (fun n => ∫ z, F n z ∂P n) atTop (𝓝 (∫ z, f z ∂μ)) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  have he : 0 < ε / 3 := by positivity
  have htail : Tendsto (fun R : ℝ => C ^ 2 * B / R) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_id
  have hlim := Metric.tendsto_nhds.mp (truncateValue_integral_limit hf) _ he
  obtain ⟨R,hR,hsmall,hclose⟩ := ((eventually_gt_atTop (0 : ℝ)).and
    ((htail.eventually (gt_mem_nhds he)).and hlim)).exists
  filter_upwards [Metric.tendsto_nhds.mp (ht R hR) _ he] with n hn
  have hbound := (fourth_tail (μ := P n) hR (hi n) (h4 n) (hb n)).trans
    (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left (hB n) (sq_nonneg C)) hR.le)
  rw [Real.dist_eq] at hclose hn ⊢
  have ht1 := abs_le.mp hbound
  have ht2 := abs_lt.mp hn
  have ht3 := abs_lt.mp hclose
  apply abs_lt.mpr
  constructor <;> linarith

#print axioms untruncate_quadratic

end Paper2.Period
