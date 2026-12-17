import Pilot.Analysis.FPSProbability
import Pilot.Paper3Full.BallSlice

open Real Filter Topology
noncomputable section
namespace Paper3.FPSProbability
open Paper3.FPS Paper3.Asymptotic

/-- The probability from the product law equals the one-dimensional slice ratio. -/
theorem two_coefficient {d : ℕ} (hd : 0 < d) : p (ballLaw d) 2 = q d := by
  have h : overlap (ballLaw d) = 1 - q d := Paper3.BallSlice.overlap_eq d hd
  rw [p_two, h, sub_sub_cancel]

theorem ball_coeff {d : ℕ} (hd : 0 < d) : Coeff d (p (ballLaw d)) where
  zero := p_zero _
  one := p_one _
  two := two_coefficient hd
  nn := fun n => (p_mem (ballLaw d) n).1
  conv := fun _ ha => terms (p_mem (ballLaw d)) ha

/-- Release paper 3, comparison of sufficient criteria, with the maximum attained. -/
theorem fps_comparison :
    (∀ d : ℕ, 2 ≤ d →
      (∃ a : ℝ, 0 < a ∧ opt (p (ballLaw d)) = a / series (p (ballLaw d)) a) ∧
      opt (p (ballLaw d)) ≤ 1/(1+√(2*q d)) ∧
      1/(1+√(2*q d)) ≤ 1/(1+√(3*√3/(2*π))) ∧
      1/(1+√(3*√3/(2*π))) < 524/1000 ∧ (524:ℝ)/1000 < 52536/100000) ∧
    Tendsto (fun d => opt (p (ballLaw d))) atTop (𝓝 (1/exp 1)) := by
  refine ⟨?_, uniform_ball_fps_limit⟩
  intro d hd
  have e : 3*√3/(2*π) = 2*q 2 := by rw [q_two]; ring
  have ht := (fps_strict (ball_coeff (d := 2) (by decide)) le_rfl).2
  rw [e]
  refine ⟨ball_max (by omega), fps_opt (ball_coeff (by omega)) hd, ?_, ht⟩
  apply one_div_le_one_div_of_le (by positivity)
  refine add_le_add le_rfl ?_
  exact Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left (by rw [q_two]; exact q_lower d hd) (by norm_num))

#print axioms two_coefficient
#print axioms ball_coeff
#print axioms fps_comparison
end Paper3.FPSProbability
