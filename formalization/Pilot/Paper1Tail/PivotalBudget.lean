import Pilot.Paper1Tail.PivotalMoments

/-! Row cancellation and the exact reduction in undecided mass during a
single stage. The entire calculation takes place under the product law. -/
open MeasureTheory Finset Paper1Phase.FluxReal
noncomputable section
namespace Paper1Tail.Pivotal
attribute [local instance] Paper1Phase.FluxReal.uniform_prob
variable {I : Type} [Fintype I] [DecidableEq I] {x : I → ℝ}

def loss (n : ℕ) (x : I → ℝ) (k l : I) :=
  x k * x l - ∫ t, run n x t k * run n x t l ∂tape n

theorem loss_nonneg (hx : ∀ k, 0 ≤ x k ∧ x k ≤ 1) (n : ℕ) {k l : I} (hkl : k ≠ l) :
    0 ≤ loss n x k l := sub_nonneg.mpr (run_product hx n hkl)

theorem coordinate_measurable (n : ℕ) (x : I → ℝ) (k : I) :
    Measurable (fun t => run n x t k) :=
  (measurable_pi_apply k).comp (run_measurable n measurable_const measurable_id)

theorem pair_integrable (hx : ∀ k, 0 ≤ x k ∧ x k ≤ 1) (n : ℕ) (k l : I) :
    Integrable (fun t => run n x t k * run n x t l) (tape n) :=
  bounded_integrable ((coordinate_measurable n x k).mul (coordinate_measurable n x l))
    (fun t => pair_range _ (run_spec hx n t).1 k l)

theorem loss_row (hx : ∀ k, 0 ≤ x k ∧ x k ≤ 1) (n : ℕ) (k : I) :
    ∑ l, loss n x k l = 0 := by
  unfold loss
  rw [sum_sub_distrib,← Finset.mul_sum,← integral_finset_sum _ (fun l _ => pair_integrable hx n k l)]
  simp_rw [← Finset.mul_sum,fun t => (run_spec hx n t).2.1]
  rw [integral_mul_const,run_mean hx,sub_self]

theorem variance_budget (hx : ∀ k, 0 ≤ x k ∧ x k ≤ 1) (n : ℕ) (k : I) :
    (∑ l ∈ univ.erase k, loss n x k l) +
      (∫ t, run n x t k * (1-run n x t k) ∂tape n) = x k * (1-x k) := by
  have hz := loss_row hx n k
  rw [← sum_erase_add _ _ (mem_univ k)] at hz
  have hi : Integrable (fun t => run n x t k) (tape n) :=
    bounded_integrable (coordinate_measurable n x k) (fun t => (run_spec hx n t).1 k)
  have he (t : Fin n → ℝ) : run n x t k * (1-run n x t k) =
      run n x t k - run n x t k * run n x t k := by ring
  simp_rw [he]
  rw [integral_sub hi (pair_integrable hx n k k),run_mean hx]
  change (∑ l ∈ univ.erase k, loss n x k l) +
    (x k * x k - ∫ t, run n x t k * run n x t k ∂tape n) = 0 at hz
  linarith

#print axioms loss_nonneg
#print axioms coordinate_measurable
#print axioms pair_integrable
#print axioms loss_row
#print axioms variance_budget
end Paper1Tail.Pivotal
end
