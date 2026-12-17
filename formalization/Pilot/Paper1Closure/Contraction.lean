import Pilot.Paper1Closure.Cyclic

/-! Matrix to displacement map obtained by averaging over actual shifted pairs. -/
open Paper1.Boxes Paper1Full.Resampling Finset
noncomputable section
namespace Paper1.Closure
variable {d n : ℕ} [NeZero n]

def projectBox (D : Site d n → Site d n → ℝ) (h : Grid d) : ℝ :=
  (∑ x, ∑ y, shiftedWeight x y h * D x y) / (n:ℝ)^d

omit [NeZero n] in
theorem project_out (D : Site d n → Site d n → ℝ) {h : Grid d} (ho : h ∉ offsets d n) :
    projectBox D h = 0 := by simp [projectBox,shifted_out _ _ ho]

omit [NeZero n] in
theorem project_summable (D : Site d n → Site d n → ℝ) : Summable (projectBox D) := by
  apply summable_of_finite_support
  exact (offsets d n).finite_toSet.subset fun _ h => Classical.byContradiction fun e => h (project_out D e)

omit [NeZero n] in
theorem matrix_sum_bound (F : Site d n → Site d n → Grid d → ℝ) :
    (∑ h ∈ offsets d n, |(∑ x, ∑ y, F x y h) / (n:ℝ)^d|) ≤
      (∑ x, ∑ y, ∑ h ∈ offsets d n, |F x y h|) / (n:ℝ)^d := by
  simp_rw [abs_div,abs_of_nonneg (show (0:ℝ) ≤ (n:ℝ)^d by positivity)]
  rw [← sum_div]
  apply div_le_div_of_nonneg_right _ (by positivity)
  calc
    _ ≤ ∑ h ∈ offsets d n, ∑ x, ∑ y, |F x y h| := by
      refine sum_le_sum fun h _ => (abs_sum_le_sum_abs _ _).trans ?_
      exact sum_le_sum fun x _ => abs_sum_le_sum_abs _ _
    _ = _ := by
      rw [sum_comm]
      exact sum_congr rfl fun _ _ => sum_comm

theorem matrix_contraction (D E : Site d n → Site d n → ℝ) :
    (∑' h, |projectBox D h - projectBox E h|) ≤
      (∑ x, ∑ y, |D x y - E x y|) / (n:ℝ)^d := by
  have hout (h : Grid d) (ho : h ∉ offsets d n) : |projectBox D h - projectBox E h| = 0 := by
    rw [project_out D ho,project_out E ho,sub_zero,abs_zero]
  rw [tsum_eq_sum hout]
  have he (h : Grid d) : projectBox D h - projectBox E h =
      (∑ x, ∑ y, shiftedWeight x y h * (D x y - E x y)) / (n:ℝ)^d := by
    simp only [projectBox,mul_sub,sum_sub_distrib,sub_div]
  simp_rw [he]
  refine (matrix_sum_bound (fun x y h => shiftedWeight x y h * (D x y - E x y))).trans ?_
  have hs (x y : Site d n) (h : Grid d) : |shiftedWeight x y h * (D x y - E x y)| =
      shiftedWeight x y h * |D x y - E x y| := by rw [abs_mul,abs_of_nonneg (shifted_nonneg _ _ _)]
  simp only [hs,← sum_mul,shifted_mass,one_mul,le_refl]

#print axioms projectBox
#print axioms project_out
#print axioms project_summable
#print axioms matrix_sum_bound
#print axioms matrix_contraction
end Paper1.Closure
end
