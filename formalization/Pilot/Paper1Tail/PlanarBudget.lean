import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Tactic

/-! Uniform budget estimates for the nested greedy algorithm. The depth
at distance h from the last level is t h. Both the candidate count and
the prescribed power of t are absorbed before summing over h. -/
open Finset
noncomputable section
namespace Paper1Tail.Planar

def searchCost (D p : ℕ) : ℝ :=
  (∑' n : ℕ, (40000*(D:ℝ))^n / n.factorial) *
  (∑' n : ℕ, (n:ℝ)^p * (1/2:ℝ)^n)

theorem searchCost_nonneg (D p : ℕ) : 0 ≤ searchCost D p :=
  mul_nonneg (tsum_nonneg fun _ => by positivity) (tsum_nonneg fun _ => by positivity)

theorem weighted_factorial (D p n : ℕ) :
    (20000:ℝ)^n * n^p * ((D:ℝ)^n / (n+1).factorial) ≤ searchCost D p := by
  have ha := (Real.summable_pow_div_factorial (40000*(D:ℝ))).le_tsum n
    (fun _ _ => by positivity)
  have hb := (summable_pow_mul_geometric_of_norm_lt_one p
    (by norm_num : ‖(1/2:ℝ)‖ < 1)).le_tsum n (fun _ _ => by positivity)
  refine le_trans (mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_left
    (by positivity : 0 ≤ (D:ℝ)^n) (by positivity : 0 < (n.factorial:ℝ))
    (by exact_mod_cast Nat.factorial_le (Nat.le_succ n) : (n.factorial:ℝ) ≤ (n+1).factorial))
    (by positivity : 0 ≤ (20000:ℝ)^n * n^p)) ?_
  refine le_trans (le_of_eq ?_) (mul_le_mul ha hb (by positivity) (tsum_nonneg fun _ => by positivity))
  rw [show (20000:ℝ) = 40000*(1/2) by norm_num,mul_pow,mul_pow]
  ring

theorem scale_factorial (D p t h : ℕ) (ht : 1 ≤ t) (hh : 1 ≤ h) :
    (1+(t:ℝ))^2 * 10000^h * ((D:ℝ)^(t*h) / (t*h+1).factorial) ≤
      4 * searchCost D (p+2) / (t:ℝ)^p * (1/2:ℝ)^h := by
  have ht' : (1:ℝ) ≤ t := by exact_mod_cast ht
  have ht₁ : (0:ℝ) < t := by linarith
  have ha : (t:ℝ) ≤ (↑(t*h) : ℝ) := by exact_mod_cast Nat.le_mul_of_pos_right t hh
  have hb : (20000:ℝ)^h ≤ 20000^(t*h) := pow_le_pow_right₀ (by norm_num) (Nat.le_mul_of_pos_left h ht)
  have hc := pow_le_pow_left₀ (by positivity : (0:ℝ) ≤ 1+t) (by linarith : (1:ℝ)+t ≤ 2*t) 2
  have hd := pow_le_pow_left₀ ht₁.le ha (p+2)
  have he := (mul_le_mul_of_nonneg_right (mul_le_mul hb hd (by positivity) (by positivity))
    (by positivity : 0 ≤ (D:ℝ)^(t*h)/(t*h+1).factorial)).trans (weighted_factorial D (p+2) (t*h))
  refine (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hc (by positivity : (0:ℝ) ≤ 10000^h))
    (by positivity : 0 ≤ (D:ℝ)^(t*h)/(t*h+1).factorial)).trans ?_
  refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_left he (by norm_num : (0:ℝ) ≤ 4)) (by positivity : 0 ≤ (t:ℝ)^p))
    (by positivity : (0:ℝ) ≤ (1/2:ℝ)^h))
  rw [show (10000:ℝ) = 20000*(1/2) by norm_num,mul_pow,pow_add]
  field_simp
  ring

theorem budget_sum (D p t k : ℕ) (ht : 1 ≤ t) :
    (∑ i ∈ range (k+1), (1+(t:ℝ))^2 * 10000^(k-i+1) *
      ((D:ℝ)^(t*(k-i+1)) / (t*(k-i+1)+1).factorial)) ≤ 4 * searchCost D (p+2) / (t:ℝ)^p := by
  let C := 4 * searchCost D (p+2) / (t:ℝ)^p
  have hC : 0 ≤ C := div_nonneg (mul_nonneg (by norm_num) (searchCost_nonneg _ _)) (by positivity)
  refine (sum_le_sum (s:=range (k+1)) fun i _ => scale_factorial D p t (k-i+1) ht (by omega)).trans ?_
  rw [← mul_sum]
  refine mul_le_of_le_one_right hC ?_
  rw [show (∑ i ∈ range (k+1), (1/2:ℝ)^(k-i+1)) = ∑ i ∈ range (k+1), (1/2:ℝ)^(i+1) by
    simpa using sum_range_reflect (fun i => (1/2:ℝ)^(i+1)) (k+1)]
  simp_rw [pow_succ]
  rw [← sum_mul]
  have he := geom_sum_mul (1/2:ℝ) (k+1)
  linarith [show 0 ≤ (1/2:ℝ)^(k+1) by positivity]

#print axioms searchCost_nonneg
#print axioms weighted_factorial
#print axioms scale_factorial
#print axioms budget_sum
end Paper1Tail.Planar
end
