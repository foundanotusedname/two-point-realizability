import Pilot.Paper1Phase.SpectralFilterLag
import Mathlib.Analysis.SpecialFunctions.Integrals

/-! Integer harmonic orthogonality and finite normalized angular integration. -/
open MeasureTheory Real Set Paper1Phase.Spectral
open scoped InnerProductSpace
noncomputable section
namespace Paper1.RankPhase

def angular (f : ℝ → ℝ) := (∫ t in Ioc (-π) π, f t) / (2*π)
def wave (j : ℤ) (t : ℝ) := Real.cos ((j:ℝ)*t)

theorem wave_continuous (j : ℤ) : Continuous (wave j) := by unfold wave; fun_prop

theorem angular_const (r : ℝ) : angular (fun _ => r) = r := by
  rw [angular,← intervalIntegral.integral_of_le (by linarith [Real.pi_pos] : -π ≤ π),
    intervalIntegral.integral_const,smul_eq_mul,div_eq_iff (by positivity : (2:ℝ)*π ≠ 0)]
  ring

theorem angular_wave (j : ℤ) : angular (wave j) = if j = 0 then 1 else 0 := by
  by_cases h : j = 0
  · rw [if_pos h,h,show wave 0 = (fun _ => 1) by funext t; simp [wave],angular_const]
  rw [if_neg h,angular,← intervalIntegral.integral_of_le (by linarith [Real.pi_pos] : -π ≤ π)]
  unfold wave
  rw [intervalIntegral.integral_comp_mul_left _ (Int.cast_ne_zero.mpr h : (j:ℝ) ≠ 0),
    integral_cos,mul_neg,Real.sin_neg,Real.sin_int_mul_pi]
  simp

theorem angular_sum {ι : Type*} (A : Finset ι) (f : ι → ℝ → ℝ)
    (hc : ∀ i, Continuous (f i)) :
    angular (fun t => ∑ i ∈ A, f i t) = ∑ i ∈ A, angular (f i) := by
  unfold angular
  rw [integral_finset_sum A (fun i _ => (hc i).integrableOn_Icc.mono_set Ioc_subset_Icc_self),
    Finset.sum_div]

theorem angular_sub {f g : ℝ → ℝ} (hf : Continuous f) (hg : Continuous g) :
    angular (fun t => f t - g t) = angular f - angular g := by
  unfold angular
  rw [integral_sub (hf.integrableOn_Icc.mono_set Ioc_subset_Icc_self)
    (hg.integrableOn_Icc.mono_set Ioc_subset_Icc_self),sub_div]

theorem angular_mul (r : ℝ) (f : ℝ → ℝ) :
    angular (fun t => r * f t) = r * angular f := by
  unfold angular
  rw [integral_const_mul,mul_div_assoc]

theorem angular_pair (j k : ℤ) : angular (fun t => wave j t * wave k t) =
    ((if j = k then 1 else 0) + (if j = -k then 1 else 0)) / 2 := by
  have he : (fun t => wave j t * wave k t) =
      (fun t => (wave (j-k) t + wave (j+k) t) / 2) := by
    funext t
    simp only [wave,Int.cast_sub,Int.cast_add,sub_mul,add_mul,Real.cos_sub,Real.cos_add]
    ring
  rw [he,angular,integral_div,integral_add
    ((wave_continuous _).integrableOn_Icc.mono_set Ioc_subset_Icc_self)
    ((wave_continuous _).integrableOn_Icc.mono_set Ioc_subset_Icc_self),
    div_right_comm,add_div]
  change (angular (wave (j-k)) + angular (wave (j+k))) / 2 = _
  simp only [angular_wave,sub_eq_zero,add_eq_zero_iff_eq_neg]

theorem frequency_pow (k : ℕ) (t : ℝ) : frequency t ^ k = frequency (k*t) := by
  simp only [frequency,Circle.coe_exp,Complex.ofReal_mul,Complex.ofReal_natCast,
    mul_assoc,Complex.exp_nat_mul]

theorem wave_inner (j k : ℕ) (t : ℝ) :
    ⟪frequency t ^ j,frequency t ^ k⟫_ℝ = wave ((k:ℤ)-j) t := by
  rw [frequency_pow,frequency_pow,Complex.inner]
  simp only [frequency,Circle.coe_exp,Complex.exp_mul_I,Complex.mul_re,
    Complex.conj_re,Complex.conj_im,Complex.add_re,Complex.add_im,Complex.mul_im,
    Complex.I_re,Complex.I_im,← Complex.ofReal_sin,← Complex.ofReal_cos,Complex.ofReal_re,
    Complex.ofReal_im,wave,Int.cast_sub,Int.cast_natCast,sub_mul,Real.cos_sub]
  ring

theorem angular_lag (s : ℝ → ℝ) (k : ℕ) :
    (∫ t in Ioc (-π) π, s t / (2 * π) * ⟪(1:ℂ), frequency t ^ k⟫_ℝ) =
      angular (fun t => s t * wave k t) := by
  have h (t : ℝ) : ⟪(1:ℂ),frequency t ^ k⟫_ℝ = wave k t := by
    simpa using wave_inner 0 k t
  rw [angular,← integral_div]
  exact integral_congr_ae (ae_of_all _ fun t => by simp only [h]; ring)

#print axioms wave_continuous
#print axioms angular_const
#print axioms angular_wave
#print axioms angular_sum
#print axioms angular_sub
#print axioms angular_mul
#print axioms angular_pair
#print axioms frequency_pow
#print axioms wave_inner
#print axioms angular_lag
end Paper1.RankPhase
end
