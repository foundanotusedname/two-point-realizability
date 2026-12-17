import Mathlib

/-!
# Removing truncation for local observables of quadratic growth

A uniform fourth count moment gives a quantitative error for clipping
both positive and negative values of a second factorial statistic.
Only the approximating measures need a common fourth-moment estimate.
-/

open Set MeasureTheory Filter Topology
noncomputable section
namespace Paper2.Period

set_option maxHeartbeats 1600000
variable {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω}
  {Ξ : ℕ → Type} [∀ n, MeasurableSpace (Ξ n)]

def truncateValue (R x : ℝ) : ℝ := max (-R) (min x R)

theorem continuous_truncateValue (R : ℝ) : Continuous (truncateValue R) := by
  unfold truncateValue
  fun_prop

theorem truncateValue_bound {R : ℝ} (hR : 0 ≤ R) (x : ℝ) : |truncateValue R x| ≤ R := by
  exact abs_le.mpr ⟨le_max_left _ _,max_le (neg_le_self hR) (min_le_right _ _)⟩

theorem truncateValue_eq {x R : ℝ} (h : |x| ≤ R) : truncateValue R x = x := by
  rw [truncateValue,min_eq_left (abs_le.mp h).2,max_eq_right (abs_le.mp h).1]

theorem truncateValue_error {x R : ℝ} (hR : 0 < R) :
    |x - truncateValue R x| ≤ x^2 / R := by
  by_cases he : |x| ≤ R
  · rw [truncateValue_eq he,sub_self,abs_zero]
    positivity
  have hx := lt_of_not_ge he
  have h1 : |x - truncateValue R x| ≤ |x| := by
    rcases lt_or_ge x 0 with hn | hn
    · rw [abs_of_neg hn] at hx
      rw [truncateValue,min_eq_left (by linarith),max_eq_left (by linarith),
          abs_of_nonpos (by linarith),abs_of_neg hn]
      linarith
    · rw [abs_of_nonneg hn] at hx
      rw [truncateValue,min_eq_right hx.le,max_eq_right (by linarith),
          abs_of_nonneg (by linarith),abs_of_nonneg hn]
      linarith
  apply h1.trans
  rw [le_div_iff₀ hR,← sq_abs,sq]
  exact mul_le_mul_of_nonneg_left hx.le (abs_nonneg x)

theorem fourth_tail [IsProbabilityMeasure μ] {F N : Ω → ℝ} {C R : ℝ}
    (hR : 0 < R) (hi : Integrable F μ) (h4 : Integrable (fun z => N z ^ 4) μ)
    (hb : ∀ᵐ z ∂μ, |F z| ≤ C * N z ^ 2) :
    |(∫ z, F z ∂μ) - ∫ z, truncateValue R (F z) ∂μ| ≤
      (C^2 * (∫ z, N z ^ 4 ∂μ)) / R := by
  have hclip : Integrable (fun z => truncateValue R (F z)) μ := by
    apply (integrable_const R).mono'
      ((continuous_truncateValue R).comp_aestronglyMeasurable hi.aestronglyMeasurable)
    exact ae_of_all _ fun z => by rw [Real.norm_eq_abs]; exact truncateValue_bound hR.le _
  rw [← integral_sub hi hclip,← integral_const_mul,← integral_div]
  rw [← Real.norm_eq_abs]
  apply le_trans (norm_integral_le_integral_norm _)
  apply integral_mono_ae (hi.sub hclip).norm ((h4.const_mul _).div_const _)
  filter_upwards [hb] with z hz
  rw [Real.norm_eq_abs]
  apply (truncateValue_error hR).trans
  apply div_le_div_of_nonneg_right _ hR.le
  calc
    F z ^ 2 = |F z| ^ 2 := (sq_abs _).symm
    _ ≤ (C * N z ^ 2) ^ 2 := pow_le_pow_left₀ (abs_nonneg _) hz _
    _ = C ^ 2 * N z ^ 4 := by ring

theorem truncateValue_integral_limit {F : Ω → ℝ} (hi : Integrable F μ) :
    Tendsto (fun R : ℝ => ∫ z, truncateValue R (F z) ∂μ) atTop (𝓝 (∫ z, F z ∂μ)) := by
  apply tendsto_integral_filter_of_dominated_convergence (fun z => |F z|)
  · exact Eventually.of_forall fun R =>
      (continuous_truncateValue R).comp_aestronglyMeasurable hi.aestronglyMeasurable
  · filter_upwards [eventually_ge_atTop (0 : ℝ)] with R hR
    refine ae_of_all _ fun z => ?_
    rw [Real.norm_eq_abs]
    rcases le_total (|F z|) R with h | h
    · rw [truncateValue_eq h]
    · exact (truncateValue_bound hR _).trans h
  · exact hi.abs
  · refine ae_of_all _ fun z => tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_ge_atTop |F z|] with R hR
    exact (truncateValue_eq hR).symm

#print axioms continuous_truncateValue
#print axioms truncateValue_bound
#print axioms truncateValue_eq
#print axioms truncateValue_error
#print axioms fourth_tail
#print axioms truncateValue_integral_limit

end Paper2.Period
