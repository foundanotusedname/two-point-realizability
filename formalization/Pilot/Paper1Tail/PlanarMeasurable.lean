import Pilot.Paper1Tail.PlanarAction

/-! Joint measurability of the displacement tests, including both
the template coordinates and the external parameters of a bounded test. -/
open Paper1Tail.Kernel MeasureTheory Set
noncomputable section
namespace Paper1Tail.Planar

theorem bary_meas (i : Fin 3) : Measurable (fun u => bary u i) := by
  unfold bary
  refine Measurable.div ?_ continuous_area.measurable
  fin_cases i <;> simp [cross] <;> fun_prop

theorem template_u_meas (i : Idx) : Measurable fun u => (template u).u i := by
  classical
  have he (u : Triangle) : (template u).u i =
      if Good u then (Fin.cons (0:Plane) u : Idx → Plane) i else (templateOf equilateral equilateral_good).u i := by
    by_cases hu : Good u <;> simp [template,hu,templateOf]
  simp_rw [he]
  refine Measurable.ite good_open.measurableSet ?_ measurable_const
  cases i using Fin.cases with
  | zero => exact measurable_const
  | succ j => exact measurable_pi_apply j

theorem template_q_meas (i : Idx) : Measurable fun u => (template u).q i := by
  classical
  have he (u : Triangle) : (template u).q i = if Good u then (Fin.cons (1:ℝ) (fun j => -bary u j) : Idx → ℝ) i
      else (templateOf equilateral equilateral_good).q i := by
    by_cases hu : Good u <;> simp [template,hu,templateOf]
  simp_rw [he]
  refine Measurable.ite good_open.measurableSet ?_ measurable_const
  cases i using Fin.cases with
  | zero => exact measurable_const
  | succ j => exact (bary_meas j).neg

theorem test_meas {Ω : Type*} [MeasurableSpace Ω] {u : Ω → Triangle} (hu : Measurable u)
    {f : Ω → Plane → ℝ} (hf : Measurable (Function.uncurry f)) (S : ℝ) :
    Measurable (fun ω => (template (u ω)).test S (f ω)) := by
  have h : Measurable (fun p : Ω × ℝ => (p.2^3)⁻¹ * pairSum (template (u p.1)) p.2 (f p.1)) := by
    refine (measurable_snd.pow_const 3).inv.mul ?_
    refine Finset.measurable_sum _ fun i _ => Finset.measurable_sum _ fun j _ => ?_
    have h₁ : Measurable (fun p : Ω × ℝ => u p.1) := hu.comp measurable_fst
    exact (((template_q_meas i).comp h₁).mul ((template_q_meas j).comp h₁)).mul
      (hf.comp (measurable_fst.prodMk (measurable_snd.smul
        (((template_u_meas j).comp h₁).sub ((template_u_meas i).comp h₁)))))
  exact (h.stronglyMeasurable.integral_prod_right' (ν:=volume.restrict (Ioi S))).measurable

theorem test_bound {S M : ℝ} (hs : 0 < S) (t : Template) {f : Plane → ℝ} (hf : ∀ z, |f z| ≤ M) :
    |t.test S f| ≤ 2*M/S^2 := by
  have h : 2*M/S^2 = ∫ r in Ioi S, (r^3)⁻¹ * (4*M) := by rw [integral_mul_const,inv_cube_total hs]; ring
  rw [h,← Real.norm_eq_abs]
  apply norm_integral_le_of_norm_le ((inv_cube_int hs).integrable.mul_const _)
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with r hr
  have hr0 : 0 < r := hs.trans hr
  rw [Real.norm_eq_abs,abs_mul,abs_of_pos (show 0 < (r^3)⁻¹ by positivity)]
  exact mul_le_mul_of_nonneg_left (pair_bound t r hf) (by positivity)

#print axioms bary_meas
#print axioms template_u_meas
#print axioms template_q_meas
#print axioms test_meas
#print axioms test_bound
end Paper1Tail.Planar
end
