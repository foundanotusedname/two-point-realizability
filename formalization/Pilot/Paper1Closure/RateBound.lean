import Pilot.Paper1Closure.ErrorRate

/-! A bound by a single constant divided by the square root of the side
length, for every positive side length under a finite first moment. -/
open Paper1Full.Resampling
noncomputable section
namespace Paper1.Closure
variable {d : ℕ} {C : Grid d → ℝ}

theorem error_rate {φ : ℝ} (hp : 0 < φ) (hq : φ < 1) (hc : Summable C)
    (hm : Summable (fun h => radius h * |C h|)) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ n : ℕ, 0 < n → error φ C n (1/(n:ℝ)) ≤ K / Real.sqrt n := by
  let α := min φ (1-φ)
  let v := φ * (1-φ)
  let L := ∑' z, |C z|
  let M := ∑' z, radius z * |C z|
  let T := M + 1/3
  have hα : 0 < α := lt_min hp (by linarith)
  have hv : 0 ≤ v := mul_nonneg hp.le (sub_nonneg.mpr hq.le)
  have hL : 0 ≤ L := tsum_nonneg (fun _ => abs_nonneg _)
  have hM : 0 ≤ M := tsum_nonneg fun i => mul_nonneg
    (Finset.sum_nonneg (fun _ _ => abs_nonneg _)) (abs_nonneg _)
  have hT : 0 ≤ T := add_nonneg hM (by norm_num)
  refine ⟨3*M + 4/α * Real.sqrt (L*T) + T + 2*Real.sqrt T + 1/3 + (2*v+L),by positivity,?_⟩
  intro n hn
  have h1 : (1:ℝ) ≤ n := by exact_mod_cast hn
  have h2 : Real.sqrt n ≤ (n:ℝ) := by
    rw [Real.sqrt_le_iff]
    exact ⟨by linarith,by nlinarith⟩
  have h3 : 0 < Real.sqrt n := by positivity
  have aux (x : ℝ) (hx : 0 ≤ x) : x/(n:ℝ) ≤ x/Real.sqrt n :=
    div_le_div_of_nonneg_left hx h3 h2
  have hb : boundaryLoss C n ≤ M/Real.sqrt n := (loss_rate hc hm n).trans (aux M hM)
  have ht : delta C n ≤ T/(n:ℝ) := boundary_scaled hc hm n
  have hl : L*delta C n ≤ L*T/(n:ℝ) := by
    rw [mul_div_assoc]
    exact mul_le_mul_of_nonneg_left ht hL
  have hs := sqrt_rate (mul_nonneg hL hT) hl
  have hr := sqrt_rate hT ((div_le_self (delta_nonneg C n) (show 1 ≤ (n:ℝ)^d from one_le_pow₀ h1)).trans ht)
  have he := mul_le_mul_of_nonneg_right (aux 1 zero_le_one) (add_nonneg (mul_nonneg (by norm_num : (0:ℝ) ≤ 2) hv) hL)
  have hf : (1:ℝ)/(3*n) ≤ (1/3)/Real.sqrt n := by
    rw [← div_div]
    exact aux _ (by norm_num)
  have hm1 := mul_le_mul_of_nonneg_left hb (by norm_num : (0:ℝ) ≤ 3)
  have hm2 := mul_le_mul_of_nonneg_left hs (show 0 ≤ 4/α by positivity)
  have hm3 := mul_le_mul_of_nonneg_left hr (by norm_num : (0:ℝ) ≤ 2)
  have htot := add_le_add (add_le_add (add_le_add (add_le_add (add_le_add hm1 hm2)
    (ht.trans (aux T hT))) hm3) hf) he
  change 3*boundaryLoss C n + 4/α * Real.sqrt (L*delta C n) + delta C n +
    2*Real.sqrt (delta C n/(n:ℝ)^d) + 1/(3*(n:ℝ)) + 1/(n:ℝ)*(2*v+L) ≤ _
  exact htot.trans_eq (by ring)

#print axioms error_rate
end Paper1.Closure
end
