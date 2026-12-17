import Pilot.Paper1Closure.Window

/-! Windowing a summable covariance loses exactly the weighted boundary
mass. In particular the residual mass of a zero-sum covariance is small. -/
open Paper1Full.Resampling
noncomputable section
namespace Paper1.Closure
variable {d : ℕ} {C : Grid d → ℝ}

theorem window_summable (hc : Summable C) (n : ℕ) :
    Summable (fun h => window n h * C h) := by
  apply Summable.of_norm_bounded (fun h => |C h|) hc.abs
  intro h
  rw [Real.norm_eq_abs,abs_mul,abs_of_nonneg (window_bounds n h).1]
  exact mul_le_of_le_one_left (abs_nonneg _) (window_bounds n h).2

theorem loss_eq (C : Grid d → ℝ) (n : ℕ) :
    (∑' h, |window n h * C h - C h|) = boundaryLoss C n := by
  apply tsum_congr
  intro h
  rw [abs_sub_comm,show C h - window n h * C h = (1-window n h)*C h by ring,
    abs_mul,abs_of_nonneg (sub_nonneg.mpr (window_bounds n h).2)]

theorem residual_mass (hc : Summable C) (hz : (∑' h, C h) = 0) (n : ℕ) :
    |∑' h, window n h * C h| ≤ boundaryLoss C n := by
  have hs := window_summable hc n
  have h := norm_tsum_le_tsum_norm (hs.sub hc).norm
  rw [hs.tsum_sub hc,hz,sub_zero] at h
  simpa only [Real.norm_eq_abs,loss_eq] using h

#print axioms window_summable
#print axioms loss_eq
#print axioms residual_mass
end Paper1.Closure
end
