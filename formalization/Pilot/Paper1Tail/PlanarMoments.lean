import Pilot.Paper1Tail.PlanarFresh

/-! Conditional on the graph and all recipient choices, use the actual
product measure of the rounding marks to compute all first and second moments. -/
open MeasureTheory Paper1Phase.FluxReal Paper1Full.Resampling Paper1.Closure.Faces
noncomputable section
namespace Paper1Tail.Planar
attribute [local instance] Paper1Phase.FluxReal.uniform_prob
variable {I : Type} (k : ℕ) (L : I → ℕ) (P : I → Finset I)
  (β : I → I → ℝ) (b V : I → ℝ)
local notation "ξ" => noise k L P β b V

theorem noise_int (i : I) : Integrable (ξ i) (iid uniform I) := by
  exact (integrable_const ((k:ℝ)+1)).mono' (noise_meas k L P β b V i).aestronglyMeasurable
    (Filter.Eventually.of_forall fun ω => by rw [Real.norm_eq_abs]; exact noise_bound _ _ _ _ _ _ _ _)

theorem noise_product_int (i j : I) : Integrable (fun ω => ξ i ω * ξ j ω) (iid uniform I) := by
  have hm := noise_meas k L P β b V
  refine (integrable_const (((k:ℝ)+1)*((k:ℝ)+1))).mono' ((hm i).mul (hm j)).aestronglyMeasurable ?_
  refine Filter.Eventually.of_forall fun ω => ?_
  rw [Real.norm_eq_abs,abs_mul]
  exact mul_le_mul (noise_bound _ _ _ _ _ _ _ _) (noise_bound _ _ _ _ _ _ _ _) (abs_nonneg _) (by positivity)

variable [DecidableEq I] (h : Layered L P) (hk : 1 ≤ k) (hv : ∀ i, 1 ≤ V i ∧ V i ≤ (k:ℝ)^2)
include h hk hv

theorem noise_mean (i : I) : (∫ ω, ξ i ω ∂iid uniform I) = 0 := by
  rw [refresh i _ (noise_meas k L P β b V i) (noise_int k L P β b V i)]
  simp only [noise_fresh k L P β b V h i,(error_moments hk _ (hv i).1 (hv i).2).1,integral_zero]

theorem noise_variance (i : I) : (∫ ω, ξ i ω * ξ i ω ∂iid uniform I) = V i := by
  have hi := noise_meas k L P β b V i
  rw [refresh i _ (hi.mul hi) (noise_product_int k L P β b V i i)]
  simp only [noise_fresh k L P β b V h i,← sq,(error_moments hk _ (hv i).1 (hv i).2).2,
    integral_const,measureReal_univ_eq_one,one_smul]

theorem noise_cross {i j : I} (hne : i ≠ j) (ho : L i ≤ L j) :
    (∫ ω, ξ i ω * ξ j ω ∂iid uniform I) = 0 := by
  have hm := noise_meas k L P β b V
  rw [refresh j _ ((hm i).mul (hm j)) (noise_product_int k L P β b V i j)]
  simp only [noise_fresh k L P β b V h j,noise_earlier k L P β b V h hne ho,
    integral_const_mul,(error_moments hk _ (hv j).1 (hv j).2).1,mul_zero,integral_zero]

theorem noise_product (i j : I) :
    (∫ ω, ξ i ω * ξ j ω ∂iid uniform I) = if i = j then V i else 0 := by
  by_cases hij : i = j
  · subst j
    rw [if_pos rfl,noise_variance k L P β b V h hk hv]
  rw [if_neg hij]
  rcases le_total (L i) (L j) with ht | ht
  · exact noise_cross k L P β b V h hk hv hij ht
  · simp_rw [mul_comm (ξ i _)]
    exact noise_cross k L P β b V h hk hv (Ne.symm hij) ht

#print axioms noise_int
#print axioms noise_product_int
#print axioms noise_mean
#print axioms noise_variance
#print axioms noise_cross
#print axioms noise_product
end Paper1Tail.Planar
end
