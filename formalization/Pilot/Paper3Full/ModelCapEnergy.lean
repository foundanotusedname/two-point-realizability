import Pilot.Paper3Full.OptimizedExpansion

/-! Paper 3, independent blocking. In the radial expression for the squared
ball overlap, one integration is a cap tail. We keep a degree-four factor
before bounding the remaining powers by their maximum. -/
open Real MeasureTheory Set Paper3.FPS Paper3.ModelOptimum
noncomputable section
namespace Paper3.ModelCapEnergy
set_option maxHeartbeats 1200000

/-- A first moment of the cap weight, including the endpoint at 1. -/
theorem cap_first_moment {d : ℕ} (hd : 0 < d) {t : ℝ} (ht : t ∈ Icc (0:ℝ) 1) :
    (∫ s in t..1, ((d:ℝ)+1)*s*weight d s) = (root t)^(d+1) := by
  have hi : Continuous fun s : ℝ => ((d:ℝ)+1)*s*weight d s := by fun_prop
  have hc : Continuous fun s : ℝ => -(root s)^(d+1) := by fun_prop
  have hf (s : ℝ) (hs : s ∈ Ioo t 1) :
      HasDerivAt (fun x => -(root x)^(d+1)) (((d:ℝ)+1)*s*weight d s) s := by
    have h0 := ht.1.trans_lt hs.1
    have hr : 0 < root s := Real.sqrt_pos.mpr (by nlinarith [hs.2])
    have hw : weight d s = root s ^ d / root s := by
      rw [eq_div_iff hr.ne',weight,← pow_succ,Nat.sub_add_cancel hd]
    convert (((root_derivative (show s ∈ Ioo (0:ℝ) 1 from ⟨h0,hs.2⟩)).pow (d+1)).neg) using 1
    simp only [hw,Nat.cast_add,Nat.cast_one,Nat.add_sub_cancel]
    field_simp
    ring
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le ht.2 hc.continuousOn hf
    (hi.intervalIntegrable _ _), show root 1 = 0 by norm_num [root], zero_pow (by omega)]
  ring

theorem cap_tail_bound {d : ℕ} (hd : 0 < d) {t : ℝ} (ht : t ∈ Icc (0:ℝ) 1) :
    ((d:ℝ)+1)*t*(∫ s in t..1, weight d s) ≤ (root t)^(d+1) := by
  rw [← cap_first_moment hd ht,← intervalIntegral.integral_const_mul]
  refine intervalIntegral.integral_mono_on ht.2
    ((continuous_const.mul (cweight d)).intervalIntegrable _ _)
    ((show Continuous (fun s : ℝ => ((d:ℝ)+1)*s*weight d s) by fun_prop).intervalIntegrable _ _) ?_
  intro s hs
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hs.1 (by positivity)) (wpos d s)

/-- Exact maximum attained at t = 1 / √3. -/
theorem cubic_bound {t : ℝ} (ht : 0 ≤ t) : 2*t*(1-t^2) ≤ κ := by
  rw [κ,le_div_iff₀ (by positivity),← sub_nonneg]
  have hs : (√3)^3 = 3*√3 := by rw [pow_succ,Real.sq_sqrt (by norm_num)]
  have he : 4 - 2*t*(1-t^2)*(3*√3) = 2*(√3*t-1)^2*(√3*t+2) := by
    linear_combination -2*t^3*hs
  rw [he]
  positivity

/-- Keep four powers for exact integration. Multiplying by t before
using the cap bound avoids dividing by the radial variable at zero. -/
theorem energy_pointwise {d : ℕ} (hd : 4 ≤ d) {t : ℝ} (ht : t ∈ Icc (0:ℝ) 1) :
    ((d:ℝ)+1)*((2*t)^d * weight d t * (∫ s in t..1, weight d s)) ≤
      κ^(d-4)*(16*t^3*(1-t^2)^4) := by
  rcases ht.1.eq_or_lt with h|h
  · subst t
    simp [zero_pow (show d ≠ 0 by omega)]
  have hs : 0 ≤ 1-t^2 := by nlinarith [ht.2]
  have hw : weight d t * (root t)^(d+1) = (1-t^2)^d := by
    rw [weight,← pow_add,show d-1+(d+1)=2*d by omega,pow_mul,root,Real.sq_sqrt hs]
  apply le_of_mul_le_mul_left _ h
  calc
    _ = (2*t)^d * weight d t * (((d:ℝ)+1)*t*(∫ s in t..1, weight d s)) := by ring
    _ ≤ (2*t)^d * weight d t * (root t)^(d+1) :=
      mul_le_mul_of_nonneg_left (cap_tail_bound (d:=d) (by omega) ht)
        (mul_nonneg (by positivity) (wpos d t))
    _ = (2*t*(1-t^2))^d := by rw [mul_assoc,hw,← mul_pow]
    _ = (2*t*(1-t^2))^(d-4)*(2*t*(1-t^2))^4 := by rw [← pow_add,Nat.sub_add_cancel hd]
    _ ≤ κ^(d-4)*(2*t*(1-t^2))^4 := mul_le_mul_of_nonneg_right
      (pow_le_pow_left₀ (by positivity) (cubic_bound h.le) _) (by positivity)
    _ = _ := by ring

/-- The retained polynomial has integral 4/15. -/
theorem fourth_integral : (∫ t in (0:ℝ)..1, 16*t^3*(1-t^2)^4) = 4/15 := by
  let f : ℝ → ℝ := fun x => (-8/5)*(1-x^2)^5+(4/3)*(1-x^2)^6
  have hf (x : ℝ) : HasDerivAt f (16*x^3*(1-x^2)^4) x := by
    have hu := (hasDerivAt_const x (1:ℝ)).sub ((hasDerivAt_id' x).pow 2)
    convert (((hu.pow 5).const_mul (-8/5)).add ((hu.pow 6).const_mul (4/3))) using 1
    norm_num
    ring
  have hi : Continuous fun x : ℝ => 16*x^3*(1-x^2)^4 := by fun_prop
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ => hf x)
    (hi.intervalIntegrable _ _)]
  norm_num [f]

theorem fourth_normalization {d : ℕ} (hd : 2 ≤ d) :
    8/15 ≤ κ^4 * (((d:ℝ)+1)*(Z d)^2) := by
  have hk : 0 ≤ κ := (by norm_num : (0:ℝ) ≤ (7/8)^2).trans kappa_lb.le
  have hz : π/2 ≤ ((d:ℝ)+1)*(Z d)^2 := by
    rw [← Z_product hd,sq,← mul_assoc]
    exact mul_le_mul_of_nonneg_left (Z_decreasing (by omega))
      (mul_nonneg (by positivity) (Z_pos d).le)
  have he : κ^4 = 256/729 := by
    rw [κ,show (4:ℕ) = 2*2 by rfl,pow_mul,div_pow,mul_pow,Real.sq_sqrt (by norm_num)]
    norm_num
  apply le_trans _ (mul_le_mul_of_nonneg_left hz (pow_nonneg hk 4))
  rw [he]
  linarith only [Real.pi_gt_d2]

/-- The nested cap integral in the model expansion, with the exact
exponential base and without a dimension-dependent prefactor. -/
theorem cap_energy (d : ℕ) (hd : 4 ≤ d) :
    2 * (∫ t in (0:ℝ)..1, (2*t)^d * FPS.weight d t * (∫ s in t..1, FPS.weight d s)) ≤
      ModelOptimum.κ^d * (FPS.Z d)^2 := by
  have hc : Continuous fun t : ℝ => ∫ s in t..1, weight d s := by
    simp only [intervalIntegral.integral_symm 1]
    exact (intervalIntegral.continuous_primitive ((cweight d).intervalIntegrable (μ := volume)) 1).neg
  have hi : Continuous fun t : ℝ => (2*t)^d * weight d t * (∫ s in t..1, weight d s) :=
    Continuous.mul (by fun_prop) hc
  have hj : Continuous fun t : ℝ => κ^(d-4)*(16*t^3*(1-t^2)^4) := by fun_prop
  have h := intervalIntegral.integral_mono_on zero_le_one
    ((continuous_const (y:=((d:ℝ)+1)) |>.mul hi).intervalIntegrable (μ := volume) 0 1)
    (hj.intervalIntegrable 0 1) (fun _ ht => energy_pointwise hd ht)
  rw [intervalIntegral.integral_const_mul,intervalIntegral.integral_const_mul,fourth_integral] at h
  have hk : 0 ≤ κ := (by norm_num : (0:ℝ) ≤ (7/8)^2).trans kappa_lb.le
  have he : κ^d = κ^(d-4)*κ^4 := by rw [← pow_add,Nat.sub_add_cancel hd]
  apply le_of_mul_le_mul_left _ (show 0 < (d:ℝ)+1 by positivity)
  rw [he]
  linarith only [h,mul_le_mul_of_nonneg_left (fourth_normalization (d:=d) (by omega))
    (pow_nonneg hk (d-4))]

#print axioms cap_first_moment
#print axioms cap_tail_bound
#print axioms cubic_bound
#print axioms energy_pointwise
#print axioms fourth_integral
#print axioms fourth_normalization
#print axioms cap_energy
end Paper3.ModelCapEnergy
end
