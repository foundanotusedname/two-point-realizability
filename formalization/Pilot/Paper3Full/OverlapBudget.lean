import Mathlib.Data.Complex.ExponentialBounds
import Mathlib.Data.Real.Pi.Bounds
import Mathlib.Tactic

/-! Real certificates for the overlap budget in Theorem 1 and the root
comparison in the independent-blocking asymptotic estimate. -/
open Real Set
noncomputable section
namespace Paper3.OverlapBudget
set_option maxHeartbeats 1200000

def mean (T : ℝ) : ℝ :=
  (1/2 - 2*exp (-T) + (3/2+T)*exp (-T)^2)/(1-exp (-T))^2
def budget (T A r : ℝ) := r + mean T * (1-A*r^2)
def overlap2 := 1 - 3*√3/(4*π)
def root (m A : ℝ) := 2*(1-m)/(1+√(1-4*A*m*(1-m)))

theorem overlap2_gt : 58650/100000 < overlap2 := by
  have hs : √3 < 1732051/1000000 := by
    nlinarith [Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 3)]
  unfold overlap2
  rw [lt_sub_comm,div_lt_iff₀ (by positivity)]
  linarith [Real.pi_gt_d6]

theorem log_nine : log 9 < 2197224578/1000000000 := by
  rw [Real.log_lt_iff_lt_exp (by norm_num : (0:ℝ) < 9),
    show (2197224578:ℝ)/1000000000 = 1+1+98612289/500000000 by norm_num,
    exp_add, exp_add]
  have h := Real.sum_le_exp_of_nonneg
    (by norm_num : (0:ℝ) ≤ 98612289/500000000) 10
  norm_num [Finset.sum_range_succ,Nat.factorial] at h
  exact lt_of_lt_of_le (by norm_num) (mul_le_mul
    (mul_self_le_mul_self (by norm_num : (0:ℝ) ≤ 2.7182818283) exp_one_gt_d9.le)
    h (by norm_num) (by positivity))

theorem log_ten : log 10 < 2302585094/1000000000 := by
  rw [Real.log_lt_iff_lt_exp (by norm_num : (0:ℝ) < 10),
    show (2302585094:ℝ)/1000000000 = 1+1+151292547/500000000 by norm_num,
    exp_add, exp_add]
  have h := Real.sum_le_exp_of_nonneg
    (by norm_num : (0:ℝ) ≤ 151292547/500000000) 11
  norm_num [Finset.sum_range_succ,Nat.factorial] at h
  exact lt_of_lt_of_le (by norm_num) (mul_le_mul
    (mul_self_le_mul_self (by norm_num : (0:ℝ) ≤ 2.7182818283) exp_one_gt_d9.le)
    h (by norm_num) (by positivity))

theorem uniform (A : ℝ) (ha : 0 ≤ A) :
    ∃ r ∈ Ioc (0:ℝ) 1, (1-exp (-log 8))*r = 52536/100000 ∧
      budget (log 8) A r + 81/10^7 ≤ 1 := by
  have he : exp (-log 8) = 1/8 := by rw [exp_neg,exp_log (by norm_num),one_div]
  have hl : log 8 = 3 * log 2 := by
    rw [show (8:ℝ) = 2^3 by norm_num,log_pow]; norm_num
  refine ⟨52536/100000 * (8/7), by constructor <;> norm_num, by rw [he]; norm_num, ?_⟩
  have hm : 0 ≤ mean (log 8) := by
    unfold mean
    rw [he]
    apply div_nonneg _ (sq_nonneg _)
    linarith [log_pos (by norm_num : (1:ℝ)<8)]
  unfold budget
  have h := mul_nonneg hm ha
  unfold mean at h ⊢
  rw [he,hl] at h ⊢
  norm_num at h ⊢
  linarith [log_two_lt_d9]

theorem planar (A : ℝ) (ha : overlap2 ≤ A) :
    ∃ r ∈ Ioc (0:ℝ) 1, (1-exp (-log 10))*r = 63358/100000 ∧
      budget (log 10) A r + 35/10^7 ≤ 1 := by
  have he : exp (-log 10) = 1/10 := by rw [exp_neg,exp_log (by norm_num),one_div]
  refine ⟨63358/100000 * (10/9), by constructor <;> norm_num, by rw [he]; norm_num, ?_⟩
  have hm : 0 ≤ mean (log 10) := by
    unfold mean
    rw [he]
    apply div_nonneg _ (sq_nonneg _)
    linarith [log_pos (by norm_num : (1:ℝ)<10)]
  unfold budget
  have h := mul_le_mul_of_nonneg_left (overlap2_gt.le.trans ha) hm
  unfold mean at h ⊢
  rw [he] at h ⊢
  norm_num at h ⊢
  linarith [log_ten]

theorem spatial (A : ℝ) (ha : 15/32 ≤ A) :
    ∃ r ∈ Ioc (0:ℝ) 1, (1-exp (-log 9))*r = 60371/100000 ∧
      budget (log 9) A r + 17/10^7 ≤ 1 := by
  have he : exp (-log 9) = 1/9 := by rw [exp_neg,exp_log (by norm_num),one_div]
  refine ⟨60371/100000 * (9/8), by constructor <;> norm_num, by rw [he]; norm_num, ?_⟩
  have hm : 0 ≤ mean (log 9) := by
    unfold mean
    rw [he]
    apply div_nonneg _ (sq_nonneg _)
    linarith [log_pos (by norm_num : (1:ℝ)<9)]
  unfold budget
  have h := mul_le_mul_of_nonneg_left ha hm
  unfold mean at h ⊢
  rw [he] at h ⊢
  norm_num at h ⊢
  linarith [log_nine]

theorem root_exact {m A : ℝ} (hm : 0 ≤ m) (hm' : m ≤ 1/2) (ha : A < 1) :
    root m A ∈ Ioc (0:ℝ) 1 ∧ root m A + m*(1-A*(root m A)^2) = 1 := by
  let s := √(1-4*A*m*(1-m))
  have h0 : 0 ≤ 1-4*A*m*(1-m) := by
    nlinarith [sq_nonneg (1-2*m),mul_nonneg (sub_nonneg.mpr ha.le)
      (mul_nonneg hm (show 0 ≤ 1-m by linarith))]
  have hs : 0 ≤ s := sqrt_nonneg _
  have hsq : s^2 = 1-4*A*m*(1-m) := Real.sq_sqrt h0
  have hden : 0 < 1+s := by linarith
  have hle : 1-2*m ≤ s := by
    nlinarith [mul_nonneg (sub_nonneg.mpr ha.le)
      (mul_nonneg hm (show 0 ≤ 1-m by linarith))]
  change 2*(1-m)/(1+s) ∈ Ioc (0:ℝ) 1 ∧
    2*(1-m)/(1+s)+m*(1-A*(2*(1-m)/(1+s))^2) = 1
  refine ⟨⟨div_pos (by linarith) hden,(div_le_one hden).mpr (by linarith)⟩,?_⟩
  field_simp
  nlinarith [congrArg (fun z : ℝ => (1-m)*z) hsq]

theorem root_stability {m A r ε : ℝ} (hm : 0 ≤ m) (hm' : m ≤ 1/2)
    (hA : 0 ≤ A) (ha : A < 1) (hr : r ≤ 1) (he : 0 ≤ ε)
    (h : r + m*(1-A*r^2) ≤ 1+ε) : r ≤ root m A + ε/(1-A) := by
  obtain ⟨⟨_,hu⟩,heq⟩ := root_exact hm hm' ha
  by_cases hle : r ≤ root m A
  · exact hle.trans (le_add_of_nonneg_right (div_nonneg he (sub_nonneg.mpr ha.le)))
  have hh : m*(r+root m A) ≤ 1 := by
    nlinarith [mul_le_mul_of_nonneg_left (add_le_add hr hu) hm]
  rw [← sub_le_iff_le_add',le_div_iff₀ (by linarith : 0 < 1-A)]
  nlinarith [mul_nonneg (sub_nonneg.mpr (le_of_not_ge hle))
    (mul_nonneg hA (sub_nonneg.mpr hh))]


#print axioms overlap2_gt
#print axioms log_nine
#print axioms log_ten
#print axioms uniform
#print axioms planar
#print axioms spatial
#print axioms root_exact
#print axioms root_stability
end Paper3.OverlapBudget
