import Pilot.Paper3Full.GhostOverlap
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace

/-! Dilation laws for a packed ball of arbitrary prescribed mass. -/
open MeasureTheory Set Paper3.Ghost Paper3.GhostOverlap
open Paper3.BallSlice (E V V_pos)
noncomputable section
namespace Paper3.ModelBallScale
variable {d : ℕ} {R L : ℝ}

def ball (d : ℕ) (R : ℝ) (x : E d) := unitKernel d (R⁻¹ • x)

theorem ball_indicator (d : ℕ) (hr : 0 < R) :
    ball d R = (Metric.closedBall (0 : E d) R).indicator (fun _ => (1 : ℝ)) := by
  funext x
  have he : R⁻¹ • x ∈ BallSlice.B d ↔ x ∈ Metric.closedBall (0 : E d) R := by
    simp only [BallSlice.B,Metric.mem_closedBall,dist_zero_right,norm_smul,
      Real.norm_eq_abs,abs_of_pos (inv_pos.mpr hr),inv_mul_le_iff₀ hr,mul_one]
  by_cases h : x ∈ Metric.closedBall (0 : E d) R
  · rw [ball,unitKernel,indicator_of_mem (he.mpr h), indicator_of_mem h]
  · rw [ball,unitKernel,indicator_of_not_mem (mt he.mp h), indicator_of_not_mem h]

theorem scale (f : E d → ℝ) (hr : 0 ≤ R) :
    (∫ x, f (R⁻¹ • x)) = R^d * ∫ x, f x := by
  rw [Measure.integral_comp_inv_smul_of_nonneg volume f hr,finrank_euclideanSpace_fin,smul_eq_mul]

theorem ball_mass (d : ℕ) (hr : 0 ≤ R) : (∫ x, ball d R x) = R^d*V d := by
  unfold ball
  rw [scale (unitKernel d) hr,unit_mass]

theorem ball_good (d : ℕ) (hr : 0 < R) : Good volume (R^d*V d) (ball d R) := by
  refine ⟨(unit_meas d).comp (measurable_const.smul measurable_id),fun _ => unit_box d _,
    (unit_integrable d).comp_smul (inv_ne_zero hr.ne'),(ball_mass d hr.le).le⟩

theorem covering (hd : 0 < d) (hl : V d ≤ L) :
    ∃ R : ℝ, 1 ≤ R ∧ R^d*V d = L ∧ Good volume L (ball d R) ∧
      (∫ x, ball d R x) = L ∧ unitKernel d ≤ ball d R := by
  have hq := (one_le_div (V_pos d)).mpr hl
  let R := (L/V d)^((d:ℝ)⁻¹)
  have hr : 1 ≤ R := Real.one_le_rpow hq (by positivity)
  have hp := zero_lt_one.trans_le hr
  have he : R^d*V d = L := by
    rw [show R^d = L/V d from Real.rpow_inv_natCast_pow (zero_le_one.trans hq) hd.ne',
      div_mul_cancel₀ _ (V_pos d).ne']
  refine ⟨R,hr,he,he ▸ ball_good d hp,(ball_mass d hp.le).trans he,?_⟩
  rw [ball_indicator d hp]
  intro x
  by_cases h : x ∈ BallSlice.B d
  · have h' : x ∈ Metric.closedBall (0 : E d) R := Metric.closedBall_subset_closedBall hr h
    simp [unitKernel,h,h']
  · simp only [unitKernel,indicator_of_not_mem h]
    exact indicator_nonneg (fun _ _ => zero_le_one) _

theorem ball_conv (hr : 0 ≤ R) (x : E d) :
    conv volume (ball d R) x = R^d * conv volume (unitKernel d) (R⁻¹ • x) := by
  unfold conv ball
  simpa only [smul_sub] using scale (fun y => unitKernel d y * unitKernel d (R⁻¹ • x-y)) hr

theorem ball_gain (d : ℕ) (hr : 0 ≤ R) :
    gain volume (ball d R) = overlap volume (unitKernel d) * (R^d*V d)^2 := by
  have hv := V_pos d
  rw [overlap,unit_mass]
  unfold gain
  simp_rw [ball_conv hr,ball,mul_left_comm _ (R^d)]
  rw [integral_const_mul,scale (fun y => unitKernel d y * conv volume (unitKernel d) y) hr]
  field_simp
  ring

theorem ball_energy (d : ℕ) (hr : 0 ≤ R) :
    (∫ x, (conv volume (ball d R) x)^2) = (R^d)^3 * ∫ x, (conv volume (unitKernel d) x)^2 := by
  simp_rw [ball_conv hr,mul_pow]
  rw [integral_const_mul,scale (fun y => (conv volume (unitKernel d) y)^2) hr]
  ring

#print axioms ball_indicator
#print axioms scale
#print axioms ball_mass
#print axioms ball_good
#print axioms covering
#print axioms ball_conv
#print axioms ball_gain
#print axioms ball_energy
end Paper3.ModelBallScale
end
