import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Tactic

/-! Scale summation for the planar radius. A fourth moment for the geometry
budget suffices to preserve the exact exponent two. -/
open Finset
noncomputable section
namespace Paper1Tail.Planar

def penalty (j : ℕ) : ℝ := (1/10000:ℝ)^j

theorem penalty_sum : HasSum penalty (1-(1/10000:ℝ))⁻¹ :=
  hasSum_geometric_of_lt_one (by norm_num) (by norm_num)

theorem penalty_pos (j : ℕ) : 0 < penalty j := by unfold penalty; positivity

theorem penalty_cancel (j : ℕ) : penalty j * ((100:ℝ)^j)^2 = 1 := by
  rw [penalty,← pow_mul,mul_comm j 2,pow_mul,← mul_pow]
  norm_num

theorem prefix_bound {C : ℝ} (hC : 0 ≤ C) (k : ℕ) (f : ℕ → ℝ)
    (h : ∀ j, f j ≤ C*penalty j*((100:ℝ)^j / 100^k)^4) :
    (∑ j ∈ range k, f j) ≤ C*penalty k := by
  have he (j) : C*penalty j*((100:ℝ)^j / 100^k)^4 = (C/(100^k)^4)*10000^j := by
    have hj : ((100:ℝ)^j)^2 = 10000^j := by rw [← pow_mul,mul_comm j 2,pow_mul]; norm_num
    rw [div_pow,show ((100:ℝ)^j)^4 = ((100^j)^2)^2 by ring,← hj]
    linear_combination (C*((100:ℝ)^j)^2/(100^k)^4)*penalty_cancel j
  have hp : (∑ j ∈ range k, (10000:ℝ)^j) ≤ 10000^k := by
    have ht := geom_sum_mul (10000:ℝ) k
    nlinarith [show 0 ≤ (10000:ℝ)^k by positivity]
  refine (sum_le_sum (s:=range k) (fun j _ => (h j).trans_eq (he j))).trans ?_
  rw [← mul_sum]
  refine (mul_le_mul_of_nonneg_left hp (by positivity : 0 ≤ C/(100^k:ℝ)^4)).trans_eq ?_
  rw [← he,div_self (by positivity : (100:ℝ)^k ≠ 0),one_pow,mul_one]

theorem two_sided_scale {C : ℝ} (hC : 0 ≤ C) (k : ℕ) (f : ℕ → ℝ)
    (hp : ∀ j, 0 ≤ f j) (h₁ : ∀ j, f j ≤ C*penalty j)
    (h₂ : ∀ j, f j ≤ C*penalty j*((100:ℝ)^j / 100^k)^4) :
    Summable f ∧ (∑' j, f j) ≤ 3*(C*penalty k) := by
  have hs := Summable.of_nonneg_of_le hp h₁ (penalty_sum.summable.mul_left C)
  refine ⟨hs,?_⟩
  rw [← hs.sum_add_tsum_nat_add k]
  have hf (n : ℕ) : f (n+k) ≤ C*penalty k*penalty n := by
    refine (h₁ _).trans_eq ?_
    rw [penalty,penalty,penalty,pow_add]
    ring
  have ht := penalty_sum.mul_left (C*penalty k)
  have hq := Summable.of_nonneg_of_le (fun n => hp (n+k)) hf ht.summable
  refine (add_le_add (prefix_bound hC k f h₂) (hq.tsum_le_tsum hf ht.summable)).trans ?_
  rw [ht.tsum_eq]
  have hx := mul_nonneg hC (penalty_pos k).le
  linarith

#print axioms penalty_sum
#print axioms penalty_pos
#print axioms penalty_cancel
#print axioms prefix_bound
#print axioms two_sided_scale
end Paper1Tail.Planar
end
