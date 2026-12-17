import Pilot.Paper1Tail.PlanarTriangle

/-! A concrete point of the open triangle region, with all inequalities
strict. It gives the original template type a nondegenerate witness. -/
open Paper1Tail.Kernel
noncomputable section
namespace Paper1Tail.Planar

def equilateral : Triangle := ![!₂[(1:ℝ),0],!₂[(-1:ℝ)/2,Real.sqrt 3/2],!₂[(-1:ℝ)/2,-Real.sqrt 3/2]]

theorem coord_norm (z : Plane) : ‖z‖^2 = z 0 ^ 2 + z 1 ^ 2 := by
  rw [PiLp.norm_sq_eq_of_L2]
  simp [Fin.sum_univ_succ,Real.norm_eq_abs]

theorem equilateral_norm (i : Fin 3) : ‖equilateral i‖ = 1 := by
  have h : ‖equilateral i‖^2 = 1 := by
    rw [coord_norm]
    fin_cases i <;> norm_num [equilateral] <;> nlinarith [Real.sq_sqrt (show (0:ℝ) ≤ 3 by norm_num)]
  nlinarith [norm_nonneg (equilateral i)]

theorem equilateral_edge {i j : Fin 3} (hij : i ≠ j) : ‖equilateral j - equilateral i‖^2 = 3 := by
  rw [coord_norm]
  fin_cases i <;> fin_cases j <;> norm_num [equilateral] at hij ⊢ <;>
    nlinarith [Real.sq_sqrt (show (0:ℝ) ≤ 3 by norm_num)]

theorem equilateral_area : area equilateral = 3 * Real.sqrt 3 / 2 := by
  unfold area
  rw [show equilateral 2 = !₂[(-1:ℝ)/2,-Real.sqrt 3/2] from rfl]
  norm_num [cross,equilateral]
  ring

theorem equilateral_bary (i : Fin 3) : bary equilateral i = 1/3 := by
  have ha : area equilateral ≠ 0 := by rw [equilateral_area]; positivity
  rw [bary,div_eq_iff ha,equilateral_area]
  rw [show equilateral 2 = !₂[(-1:ℝ)/2,-Real.sqrt 3/2] from rfl]
  fin_cases i <;> norm_num [cross,equilateral] <;> ring

theorem equilateral_good : Good equilateral := by
  refine ⟨by rw [equilateral_area]; positivity,fun i => ?_,fun i => ?_,fun i j hij => ?_⟩
  · rw [equilateral_bary]; norm_num
  · rw [equilateral_norm]; norm_num
  · have hs := equilateral_edge hij
    constructor <;> nlinarith [norm_nonneg (equilateral j - equilateral i)]

theorem template_nonempty : Nonempty Template := ⟨templateOf equilateral equilateral_good⟩

#print axioms coord_norm
#print axioms equilateral_norm
#print axioms equilateral_edge
#print axioms equilateral_area
#print axioms equilateral_bary
#print axioms equilateral_good
#print axioms template_nonempty
end Paper1Tail.Planar
end
