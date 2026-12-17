import Pilot.Paper3Full.ModelResponse

/-! Paper 3, Theorem `thm:model`. Integrate the two inverse-response
bounds for a fixed point, retaining its actual mass and its exact overlap
with the unit ball. The mass is allowed to be strictly below the budget. -/
open MeasureTheory Real Set Paper3.Ghost Paper3.GhostOverlap Paper3.ModelResponse
open Paper3.BallSlice (E V)
noncomputable section
namespace Paper3.ModelIntegrated
set_option maxHeartbeats 1000000
variable {d : ℕ} {H B : ℝ} {b : E d → ℝ}

theorem dominated_unit_good (hb : Good volume B b) (hj : unitKernel d ≤ b) :
    Good volume B (unitKernel d) :=
  ⟨unit_meas d,unit_box d,unit_integrable d,
    (integral_mono (unit_integrable d) hb.int hj).trans hb.mass⟩

theorem conv_sq_integrable (hb : Good volume B b) :
    Integrable (fun x => (conv volume b x)^2) := by
  apply ((conv_integrable hb).const_mul B).mono' ((conv_meas hb).pow_const 2).aestronglyMeasurable
  filter_upwards with x
  rw [Real.norm_eq_abs,abs_of_nonneg (sq_nonneg _),sq]
  exact mul_le_mul_of_nonneg_right (conv_box hb x).2 (conv_box hb x).1

theorem outside_eq (hb : Good volume B b) (hj : unitKernel d ≤ b) :
    (∫ x, (1-unitKernel d x)*conv volume b x) =
      (∫ x, b x)^2 - (∫ x, unitKernel d x * conv volume b x) := by
  simp_rw [sub_mul,one_mul]
  rw [integral_sub (conv_integrable hb) (inside_integrable (dominated_unit_good hb hj) hb),
    conv_mass hb]

/-- For a nonnegative quadratic penalty the integral over the complement
of the ball can be bounded above by the full convolution energy. -/
theorem integrate_response (hB : 0 < B) (hb : Good volume B b) (hj : unitKernel d ≤ b)
    (he : b = update volume H B (unitKernel d) b) {a q : ℝ} (hq : 0 ≤ q)
    (hf : ∀ z ∈ Icc (0:ℝ) 1, a*z - q*z^2 ≤ response H z) :
    V d + (a/B)*((∫ x, b x)^2 - (∫ x, unitKernel d x * conv volume b x)) -
      (q/B^2)*(∫ x, (conv volume b x)^2) ≤ ∫ x, b x := by
  have ho := outside_integrable (dominated_unit_good hb hj) hb
  have hi : Integrable (fun x => unitKernel d x + a/B*((1-unitKernel d x)*conv volume b x)) :=
    (unit_integrable d).add (ho.const_mul (a/B))
  have hs := (conv_sq_integrable hb).const_mul (q/B^2)
  rw [← unit_mass d,← outside_eq hb hj,← integral_const_mul,← integral_const_mul,
    ← integral_add (unit_integrable d) (ho.const_mul _),← integral_sub hi hs]
  refine integral_mono (hi.sub hs) hb.int ?_
  intro x
  change unitKernel d x + a/B * ((1-unitKernel d x)*conv volume b x) -
    q/B^2 * (conv volume b x)^2 ≤ b x
  have hz := ratio_mem hB hb x
  have hr := mul_le_mul_of_nonneg_left (hf _ hz) (sub_nonneg.mpr (unit_box d x).2)
  have hpen := mul_nonneg (unit_box d x).1 (mul_nonneg hq (sq_nonneg (conv volume b x / B)))
  conv_rhs => rw [congrFun he x,update]
  rw [show a/B*((1-unitKernel d x)*conv volume b x) =
        (1-unitKernel d x)*(a*(conv volume b x/B)) by ring,
      show q/B^2*(conv volume b x)^2 = q*(conv volume b x/B)^2 by ring]
  linarith only [hr,hpen]

/-- The integrated linear estimate used for the strict bound in each dimension. -/
theorem linear_mass (hh : H ∈ Ioc (0:ℝ) 1) (hB : 0 < B) (hb : Good volume B b)
    (hj : unitKernel d ≤ b) (he : b = update volume H B (unitKernel d) b) :
    V d + ((1-exp (-ModelOptimum.m H))/B)*
      ((∫ x, b x)^2 - (∫ x, unitKernel d x * conv volume b x)) ≤ ∫ x, b x := by
  simpa only [zero_div,zero_mul,sub_zero] using
    integrate_response hB hb hj he (a:=1-exp (-ModelOptimum.m H)) (q:=0) le_rfl
      (fun z hz => by simpa only [zero_mul,sub_zero] using response_linear hh hz)

/-- The integrated second-order estimate used for the geometric error. -/
theorem quad_mass (hh : H ∈ Ioc (0:ℝ) 1) (hB : 0 < B) (hb : Good volume B b)
    (hj : unitKernel d ≤ b) (he : b = update volume H B (unitKernel d) b) :
    V d + (ModelOptimum.m H/B)*((∫ x, b x)^2 - (∫ x, unitKernel d x * conv volume b x)) -
      (ModelOptimum.m H^2/B^2)*(∫ x, (conv volume b x)^2) ≤ ∫ x, b x :=
  integrate_response hB hb hj he (sq_nonneg _) (fun _ hz => response_quad hh hz.1)

theorem excess_mem (hh : H ∈ Ioc (0:ℝ) 1) (hB : 0 < B) (hb : Good volume B b)
    (hj : unitKernel d ≤ b) (he : b = update volume H B (unitKernel d) b) (x : E d) :
    b x - unitKernel d x ∈ Icc 0 ((ModelOptimum.m H/B)*conv volume b x) := by
  refine ⟨sub_nonneg.mpr (hj x),?_⟩
  have hr := response_bound hh (ratio_mem hB hb x)
  calc
    _ = (1-unitKernel d x)*response H (conv volume b x/B) := by
      conv_lhs => rw [congrFun he x,update]
      ring
    _ ≤ response H (conv volume b x/B) :=
      mul_le_of_le_one_left hr.1 (sub_le_self _ (unit_box d x).1)
    _ ≤ _ := hr.2.1.trans_eq (by ring)

theorem excess_le (hh : H ∈ Ioc (0:ℝ) 1) (hB : 0 < B) (hb : Good volume B b)
    (hj : unitKernel d ≤ b) (he : b = update volume H B (unitKernel d) b) (x : E d) :
    b x - unitKernel d x ≤ (ModelOptimum.m H/B)*conv volume b x :=
  (excess_mem hh hB hb hj he x).2

#print axioms dominated_unit_good
#print axioms conv_sq_integrable
#print axioms outside_eq
#print axioms integrate_response
#print axioms linear_mass
#print axioms quad_mass
#print axioms excess_mem
#print axioms excess_le
end Paper3.ModelIntegrated
end
