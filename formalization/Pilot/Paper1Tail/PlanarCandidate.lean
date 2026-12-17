import Pilot.Paper1Tail.PlanarJacobian

/-! The actual recipient kernel at one scale. Its support is localized
and the upper bound has precisely the exponent required by the area weights. -/
open MeasureTheory Metric Set Paper1Tail.Kernel
noncomputable section
namespace Paper1Tail.Planar
variable {ε R : ℝ}

def height (ε : ℝ) := (volume.real (tube ε))⁻¹

def cost (ε : ℝ) (x : Plane) (y : Triangle) (r : ℝ) := (r^9)⁻¹ * density ε (normalized x r y)

def candidate (ε R : ℝ) (x : Plane) (y : Triangle) := ∫ r in Ico R (100*R), cost ε x y r

theorem height_pos (he : 0 < ε) (hs : closedBall equilateral ε ⊆ {u | Good u}) : 0 < height ε :=
  inv_pos.mpr (ENNReal.toReal_pos (tube_pos he).ne' (tube_finite he hs).ne)

theorem cost_meas (ε : ℝ) : Measurable (fun p : (Plane × Triangle) × ℝ => cost ε p.1.1 p.1.2 p.2) := by
  have h : Measurable (fun p : (Plane × Triangle) × ℝ => normalized p.1.1 p.2 p.1.2) := by
    apply measurable_pi_lambda
    intro j
    unfold normalized
    fun_prop
  exact (measurable_snd.pow_const 9).inv.mul
    ((measurable_const.indicator (tube_open ε).measurableSet).comp h)

theorem candidate_meas (ε R : ℝ) : Measurable (Function.uncurry (candidate ε R)) :=
  ((cost_meas ε).stronglyMeasurable.integral_prod_right' (ν:=volume.restrict (Ico R (100*R)))).measurable

theorem cost_bounds (ε : ℝ) (hr : 0 < R) (x : Plane) (y : Triangle) {r : ℝ} (h : R ≤ r) :
    0 ≤ cost ε x y r ∧ cost ε x y r ≤ (R^9)⁻¹ * height ε := by
  have hh : 0 ≤ height ε := by unfold height; positivity
  have hr' := hr.trans_le h
  by_cases hu : normalized x r y ∈ tube ε
  · rw [cost,density,indicator_of_mem hu]
    exact ⟨mul_nonneg (by positivity) hh,mul_le_mul_of_nonneg_right
      (by simpa only [one_div] using one_div_le_one_div_of_le (by positivity) (pow_le_pow_left₀ hr.le h 9)) hh⟩
  · rw [cost,density,indicator_of_not_mem hu,mul_zero]
    exact ⟨le_rfl,mul_nonneg (by positivity) hh⟩

theorem cost_int (ε : ℝ) (hr : 0 < R) (x : Plane) (y : Triangle) :
    IntegrableOn (cost ε x y) (Ico R (100*R)) := by
  have hm : Measurable (cost ε x y) := by
    have h := (cost_meas ε).comp ((show Measurable (fun _ : ℝ => (x,y)) from measurable_const).prodMk measurable_id)
    simpa only [Function.comp_def,id_eq] using h
  have hi : IntegrableOn (fun _ => (R^9)⁻¹ * height ε) (Ico R (100*R)) :=
    integrableOn_const.mpr (Or.inr measure_Ico_lt_top)
  refine hi.integrable.mono' hm.aestronglyMeasurable ?_
  filter_upwards [ae_restrict_mem measurableSet_Ico] with r h
  obtain ⟨ha,hb⟩ := cost_bounds ε hr x y h.1
  rw [Real.norm_eq_abs,abs_of_nonneg ha]
  exact hb

theorem candidate_bounds (ε : ℝ) (hr : 0 < R) (x : Plane) (y : Triangle) :
    0 ≤ candidate ε R x y ∧ candidate ε R x y ≤ 99 * height ε / R^8 := by
  have hi : IntegrableOn (fun _ => (R^9)⁻¹ * height ε) (Ico R (100*R)) :=
    integrableOn_const.mpr (Or.inr measure_Ico_lt_top)
  constructor
  · apply integral_nonneg_of_ae
    filter_upwards [ae_restrict_mem measurableSet_Ico] with r h
    exact (cost_bounds ε hr x y h.1).1
  refine (integral_mono_ae (cost_int ε hr x y) hi ?_).trans_eq ?_
  · filter_upwards [ae_restrict_mem measurableSet_Ico] with r h
    exact (cost_bounds ε hr x y h.1).2
  rw [setIntegral_const,Real.volume_real_Ico_of_le (by linarith : R ≤ 100*R),smul_eq_mul]
  field_simp
  ring

theorem candidate_near (he : 0 < ε) (hs : closedBall equilateral ε ⊆ {u | Good u}) (hr : 0 < R)
    {x : Plane} {y : Triangle} (h : 0 < candidate ε R x y) (j : Fin 3) : dist (y j) x ≤ 2*100*R := by
  by_contra! hfar
  have h0 : candidate ε R x y = 0 := by
    unfold candidate
    refine setIntegral_eq_zero_of_forall_eq_zero fun r hmem => ?_
    have hr' := hr.trans_le hmem.1
    have hu : normalized x r y ∉ tube ε := by
      intro h'
      have hq := (show Good _ from tube_good he hs h').2.2.1 j
      rw [normalized,norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr hr'),← dist_eq_norm,
        ← div_eq_inv_mul] at hq
      linarith [(div_lt_iff₀ hr').mp hq.2,hmem.2]
    rw [cost,density,indicator_of_not_mem hu,mul_zero]
  exact h.ne' h0

#print axioms height_pos
#print axioms cost_meas
#print axioms candidate_meas
#print axioms cost_bounds
#print axioms cost_int
#print axioms candidate_bounds
#print axioms candidate_near
end Paper1Tail.Planar
end
