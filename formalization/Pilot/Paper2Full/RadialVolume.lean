import Pilot.Paper2Full.RadialPressure
import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-! The entropy cost of one ball is negligible on the height scale.
We keep the precise normalization of the Euclidean volume measure. -/
open Set Metric MeasureTheory Paper3.PoissonMarked Real Filter
open scoped ENNReal Topology
noncomputable section
namespace Paper2.Selection
set_option maxHeartbeats 900000

theorem trial_volume_log (d : ℕ) {j : ℝ} (hj : 0 < j) :
    log (volume (ball (0 : Space d) (j⁻¹/10))).toReal =
      log (volume (ball (0 : Space d) (1/10))).toReal - d * log j := by
  have hb := ENNReal.toReal_pos (Metric.measure_ball_pos volume (0 : Space d)
    (by norm_num : (0:ℝ) < 1/10)).ne' measure_ball_lt_top.ne
  rw [show j⁻¹ / 10 = j⁻¹ * (1/10) by ring,
    Measure.addHaar_ball_mul_of_pos volume 0 (inv_pos.mpr hj),ENNReal.toReal_mul,
    ENNReal.toReal_ofReal (by positivity),finrank_euclideanSpace_fin,
    Real.log_mul (by positivity) hb.ne',Real.log_pow,Real.log_inv]
  ring

theorem log_quadratic : Tendsto (fun j : ℕ => log (j:ℝ) / (j:ℝ)^2) atTop (𝓝 0) := by
  have ht : Tendsto (fun j : ℕ => (j:ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds ht.inv_tendsto_atTop ?_ ?_
  · filter_upwards [ht.eventually (eventually_ge_atTop 1)] with j hj
    exact div_nonneg (Real.log_nonneg hj) (sq_nonneg _)
  · filter_upwards [ht.eventually (eventually_gt_atTop 0)] with j hj
    have h := Real.log_le_sub_one_of_pos hj
    calc
      _ ≤ (j:ℝ) / (j:ℝ)^2 := div_le_div_of_nonneg_right (by linarith) (sq_nonneg _)
      _ = (j:ℝ)⁻¹ := by field_simp; ring

theorem lower_density_limit (d : ℕ) (r : ℝ) :
    Tendsto (fun j : ℕ => r+(r*log (volume (ball (0 : Space d) ((j:ℝ)⁻¹/10))).toReal - 1)/(j:ℝ)^2)
      atTop (𝓝 r) := by
  let A := log (volume (ball (0 : Space d) (1/10))).toReal
  have ht : Tendsto (fun j : ℕ => (j:ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  have hs : Tendsto (fun j : ℕ => (j:ℝ)^2) atTop atTop :=
    (tendsto_pow_atTop (by decide : (2:ℕ) ≠ 0)).comp ht
  have hl := ((tendsto_const_nhds (x:=r*A-1)).div_atTop hs).sub (log_quadratic.const_mul (r*d))
  have h : Tendsto (fun j : ℕ => r + ((r*A-1)/(j:ℝ)^2 - r*d*(log (j:ℝ)/(j:ℝ)^2))) atTop (𝓝 r) := by
    simpa only [mul_zero,sub_zero,add_zero] using (tendsto_const_nhds (x:=r)).add hl
  apply h.congr'
  filter_upwards [ht.eventually (eventually_gt_atTop 0)] with j hj
  rw [trial_volume_log d hj]
  unfold A
  ring

#print axioms trial_volume_log
#print axioms log_quadratic
#print axioms lower_density_limit
end Paper2.Selection
end
