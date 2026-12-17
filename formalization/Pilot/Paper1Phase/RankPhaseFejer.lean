import Pilot.Paper1Phase.RankPhaseOrthogonal
import Pilot.Paper1Phase.RankPhaseCounts

/-! Fejér kernels in the same angular normalization as the inverse filter.
The Fourier coefficients come from counting ordered digit pairs. -/
open MeasureTheory Real Paper1Phase.Spectral Paper1.Closure Finset
open scoped InnerProductSpace
noncomputable section
namespace Paper1.RankPhase
set_option maxHeartbeats 1100000
variable {n m : ℕ}

def fejer (n : ℕ) (t : ℝ) := ‖Paper1Phase.Spectral.block n (frequency t)‖^2 / n

theorem frequency_continuous : Continuous frequency := by
  unfold frequency
  simp only [Circle.coe_exp]
  fun_prop

theorem fejer_continuous (n : ℕ) : Continuous (fejer n) :=
  ((((block_continuous n).comp frequency_continuous).norm).pow 2).div_const _

theorem fejer_nonneg (n : ℕ) (t : ℝ) : 0 ≤ fejer n t := by unfold fejer; positivity

theorem fejer_le (n : ℕ) (t : ℝ) : fejer n t ≤ n := by
  by_cases hn : n = 0
  · simp [fejer,hn]
  have h : ‖Paper1Phase.Spectral.block n (frequency t)‖ ≤ (n:ℝ) := by
    refine (norm_sum_le _ _).trans ?_
    simp [norm_pow,frequency]
  rw [fejer,div_le_iff₀ (by positivity : 0 < (n:ℝ)),← sq]
  exact pow_le_pow_left₀ (norm_nonneg _) h 2

theorem geom_product (m n : ℕ) (z : ℂ) :
    Paper1Phase.Spectral.block (m*n) z =
      Paper1Phase.Spectral.block m z * Paper1Phase.Spectral.block n (z^m) := by
  by_cases h : z = 1
  · simp [h,Paper1Phase.Spectral.block]
  apply mul_left_cancel₀ (sub_ne_zero.mpr (Ne.symm h))
  unfold Paper1Phase.Spectral.block
  rw [← mul_assoc,mul_neg_geom_sum,mul_neg_geom_sum,mul_neg_geom_sum,pow_mul]

theorem fejer_product (m n : ℕ) (t : ℝ) :
    fejer (m*n) t = fejer m t * fejer n (m*t) := by
  unfold fejer
  rw [geom_product,frequency_pow,norm_mul,mul_pow,Nat.cast_mul,div_mul_div_comm]

theorem fejer_expand (m : ℕ) (t : ℝ) :
    fejer m t = (m:ℝ)⁻¹ * ∑ a : Fin m, ∑ b : Fin m, wave ((b.val:ℤ)-a.val) t := by
  rw [fejer,← real_inner_self_eq_norm_sq,div_eq_inv_mul]
  unfold Paper1Phase.Spectral.block
  rw [← Fin.sum_univ_eq_sum_range]
  simp only [sum_inner,inner_sum,wave_inner]
  rw [sum_comm]

theorem fejer_scaled_mean (hm : 0 < m) (hn : 0 < n) :
    angular (fun t => fejer n (m*t)) = 1 := by
  let f (a b : Fin n) (t : ℝ) := wave ((b.val:ℤ)-a.val) (m*t)
  have hc (a b : Fin n) : Continuous (f a b) := by unfold f wave; fun_prop
  have he (a b : Fin n) : angular (f a b) = if a = b then 1 else 0 := by
    have h : f a b = wave (((b.val:ℤ)-a.val)*m) := by
      funext t
      simp only [f,wave,Int.cast_mul,Int.cast_natCast,mul_assoc]
    rw [h,angular_wave]
    simp [mul_eq_zero,hm.ne',sub_eq_zero,Fin.ext_iff,eq_comm]
  have hi (a : Fin n) : Continuous (fun t => ∑ b, f a b t) :=
    continuous_finset_sum _ (fun b _ => hc a b)
  simp only [fejer_expand]
  rw [angular_mul,angular_sum univ (fun a t => ∑ b, f a b t) hi]
  simp_rw [fun a => angular_sum univ (f a) (hc a),he]
  simp [hn.ne']

theorem fejer_coefficient (hn : 0 < n) (k : ℤ) :
    angular (fun t => fejer n t * wave k t) = sideWeight n k := by
  let f (a b : Fin n) (t : ℝ) := wave ((b.val:ℤ)-a.val) t * wave k t
  have hc (a b : Fin n) : Continuous (f a b) := (wave_continuous _).mul (wave_continuous _)
  have hi (a : Fin n) : Continuous (fun t => ∑ b, f a b t) :=
    continuous_finset_sum _ (fun b _ => hc a b)
  have he : (fun t => fejer n t * wave k t) =
      (fun t => (n:ℝ)⁻¹ * ∑ a, ∑ b, f a b t) := by
    funext t
    rw [fejer_expand,mul_assoc]
    simp only [sum_mul,f]
  rw [he,angular_mul,angular_sum univ (fun a t => ∑ b, f a b t) hi]
  simp_rw [fun a => angular_sum univ (f a) (hc a)]
  simp only [f,angular_pair,← sum_div,sum_add_distrib,digit_count hn]
  rw [show sideWeight n (-k) = sideWeight n k by simp [sideWeight]]
  have hn' : (n:ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
  field_simp

#print axioms frequency_continuous
#print axioms fejer_continuous
#print axioms fejer_nonneg
#print axioms fejer_le
#print axioms geom_product
#print axioms fejer_product
#print axioms fejer_expand
#print axioms fejer_scaled_mean
#print axioms fejer_coefficient
end Paper1.RankPhase
end
