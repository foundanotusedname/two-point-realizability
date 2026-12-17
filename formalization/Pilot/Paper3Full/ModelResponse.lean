import Pilot.Paper3Full.GhostOverlap

/-! Lower bounds for the inverse response, including the full-time endpoint. -/
open MeasureTheory Real Set Paper3.Ghost Paper3.GhostOverlap
noncomputable section
namespace Paper3.ModelResponse
set_option maxHeartbeats 1000000
variable {T h z : ℝ}

theorem density_mass (hT : 0 < T) : (∫ t in (0:ℝ)..T, density T t) = 1 := by
  simpa [D] using mgf hT 0

theorem density_mean (hT : 0 < T) : (∫ t in (0:ℝ)..T, t * density T t) = m T := by
  let g := fun t => ((exp (-t)-exp (-T))/H T)^2
  have hg : ∀ t, t ≤ T → g t = survival T t := by
    intro t ht
    unfold g survival
    rw [max_eq_left (sub_nonneg.mpr (exp_le_exp.mpr (by linarith)))]
  have hv : ∀ x : ℝ, HasDerivAt g (-density T x) x := by
    intro x
    have ht := ((((hasDerivAt_id' x).neg.exp).sub_const (exp (-T))).div_const (H T)).pow 2
    unfold density
    convert ht using 1
    ring
  have hb := intervalIntegral.integral_mul_deriv_eq_deriv_mul_of_hasDerivAt
    (a:=0) (b:=T) (u:=fun t => t) (v:=g)
    (u':=fun _ => 1) (v':=fun t => -density T t)
    (by fun_prop) (by unfold g; fun_prop) (fun x _ => hasDerivAt_id' x) (fun x _ => hv x)
    (by apply Continuous.intervalIntegrable; fun_prop)
    (by apply Continuous.intervalIntegrable; unfold density; fun_prop)
  have h1 : g T = 0 := by simp [g]
  have h2 : (∫ t in (0:ℝ)..T, g t) = m T := by
    rw [← mean hT]
    apply intervalIntegral.integral_congr
    intro t ht
    rw [uIcc_of_le hT.le] at ht
    exact hg t ht.2
  simp only [mul_neg,intervalIntegral.integral_neg,h1,mul_zero,zero_mul,one_mul,h2] at hb
  linarith

theorem D_exp (hT : 0 < T) (z : ℝ) : exp (m T * z) ≤ D T z := by
  let a := exp (m T * z)
  have hd : Continuous (density T) := by unfold density; fun_prop
  have ha : (∫ t in (0:ℝ)..T, (a * z) * (t * density T t) +
      (a * (1-m T*z)) * density T t) ≤ ∫ t in (0:ℝ)..T, exp (z*t) * density T t := by
    apply intervalIntegral.integral_mono_on hT.le
      (by apply Continuous.intervalIntegrable; fun_prop)
      (by apply Continuous.intervalIntegrable; fun_prop)
    intro t ht
    have hn : 0 ≤ density T t := by
      unfold density
      exact div_nonneg (mul_nonneg (by positivity)
        (sub_nonneg.mpr (exp_le_exp.mpr (neg_le_neg ht.2)))) (sq_nonneg _)
    have hl : a * (z*t - m T*z + 1) ≤ exp (z*t) := by
      calc
        _ ≤ a * exp (z*t - m T*z) :=
          mul_le_mul_of_nonneg_left (add_one_le_exp _) (exp_pos _).le
        _ = _ := by unfold a; rw [← exp_add,add_sub_cancel]
    convert mul_le_mul_of_nonneg_right hl hn using 1
    ring
  rw [intervalIntegral.integral_add (by apply Continuous.intervalIntegrable; fun_prop)
      (by apply Continuous.intervalIntegrable; fun_prop),
    intervalIntegral.integral_const_mul,intervalIntegral.integral_const_mul,density_mass hT,
    density_mean hT,mgf hT] at ha
  change a ≤ D T z
  linarith

theorem response_exp (hh : h ∈ Ioc (0:ℝ) 1) (_hz : 0 ≤ z) :
    1 - exp (-(ModelOptimum.m h * z)) ≤ response h z := by
  by_cases e : h = 1
  · rw [e,endpoint,response,if_pos rfl]
    linarith [add_one_le_exp (-((1:ℝ)/2 * z))]
  rw [response,if_neg e,mean_eq (lt_of_le_of_ne hh.2 e), F,exp_neg,← one_div]
  exact sub_le_sub_left (one_div_le_one_div_of_le (exp_pos _) (D_exp (time_pos hh e) z)) _

theorem response_linear (hh : h ∈ Ioc (0:ℝ) 1) (hz : z ∈ Icc (0:ℝ) 1) :
    (1-exp (-ModelOptimum.m h))*z ≤ response h z := by
  have hcv := convexOn_exp.2 (Set.mem_univ (-ModelOptimum.m h)) (Set.mem_univ 0)
    hz.1 (sub_nonneg.mpr hz.2) (by ring)
  simp only [smul_eq_mul,mul_zero,add_zero,exp_zero,mul_one] at hcv
  apply le_trans _ (response_exp hh hz.1)
  rw [show -(ModelOptimum.m h*z) = z * -ModelOptimum.m h by ring]
  linarith

theorem response_fraction (hh : h ∈ Ioc (0:ℝ) 1) (hz : 0 ≤ z) :
    ModelOptimum.m h*z / (1+ModelOptimum.m h*z) ≤ response h z := by
  have h0 := mul_nonneg (slope_nonneg hh) hz
  apply le_trans _ (response_exp hh hz)
  rw [exp_neg,← one_div]
  have hd : 0 < 1 + ModelOptimum.m h*z := by linarith
  have he : 1 + ModelOptimum.m h*z ≤ exp (ModelOptimum.m h*z) := by
    rw [add_comm]; exact add_one_le_exp _
  apply le_trans _ (sub_le_sub_left (one_div_le_one_div_of_le hd he) 1)
  exact le_of_eq (by field_simp)

theorem response_quad (hh : h ∈ Ioc (0:ℝ) 1) (hz : 0 ≤ z) :
    ModelOptimum.m h*z - ModelOptimum.m h^2*z^2 ≤ response h z := by
  have h0 := mul_nonneg (slope_nonneg hh) hz
  apply le_trans _ (response_fraction hh hz)
  rw [le_div_iff₀ (by linarith : 0 < 1 + ModelOptimum.m h*z)]
  nlinarith only [pow_nonneg h0 3]

theorem mean_lower (hh : h ∈ Ioc (0:ℝ) 1) : h - 1/2 ≤ ModelOptimum.m h := by
  rcases hh.2.eq_or_lt with e | lt
  · rw [e,endpoint]; norm_num
  have ht : h ≤ -log (1-h) := by linarith [log_le_sub_one_of_pos (sub_pos.mpr lt)]
  have h0 := hh.1
  unfold ModelOptimum.m
  rw [le_div_iff₀ (by positivity : 0 < h^2)]
  nlinarith only [mul_nonneg (sub_nonneg.mpr ht) (sq_nonneg (1-h))]

theorem scaled_exp (hh : h ∈ Ioc (0:ℝ) 1) : h * exp (-ModelOptimum.m h) ≤ exp (-(1/2)) := by
  calc
    _ = exp (log h - ModelOptimum.m h) := by rw [exp_sub,exp_log hh.1,exp_neg,div_eq_mul_inv]
    _ ≤ _ := exp_le_exp.mpr (by linarith [log_le_sub_one_of_pos hh.1, mean_lower hh])

theorem model_upper {r A : ℝ} (hh : h ∈ Ioc (0:ℝ) 1) (hA : A ∈ Icc (0:ℝ) 1)
    (hr : 1-r ≥ (1-exp (-ModelOptimum.m h))*(1-A)) :
    h*r ≤ A + (1-A)*exp (-(1/2)) := by
  have he := mul_le_mul_of_nonneg_left (scaled_exp hh) (sub_nonneg.mpr hA.2)
  have ha := mul_le_mul_of_nonneg_left hh.2 hA.1
  nlinarith only [he,ha,mul_le_mul_of_nonneg_left hr hh.1.le]

#print axioms density_mass
#print axioms density_mean
#print axioms D_exp
#print axioms response_exp
#print axioms response_linear
#print axioms response_fraction
#print axioms response_quad
#print axioms mean_lower
#print axioms scaled_exp
#print axioms model_upper
end Paper3.ModelResponse
end
