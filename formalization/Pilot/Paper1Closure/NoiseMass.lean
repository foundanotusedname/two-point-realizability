import Pilot.Paper1Boxes.Filling

/-! Entrywise mass of the centered noise in a fixed-count sample. -/
open Finset Paper1.Boxes
noncomputable section
namespace Paper1.Closure
variable {S : Type} [Fintype S] [DecidableEq S]

theorem noise_row_abs (D : S → S → ℝ) (i : S) (hz : (∑ j, D i j) = 0)
    (hn : 0 ≤ D i i) (ho : ∀ j, i ≠ j → D i j ≤ 0) :
    (∑ j, |D i j|) = 2 * D i i := by
  have he (j : S) : |D i j| = (if i = j then 2 * D i i else 0) - D i j := by
    by_cases h : i = j
    · subst j
      rw [if_pos rfl, abs_of_nonneg hn]
      ring
    · rw [if_neg h,zero_sub,abs_of_nonpos (ho j h)]
  simp_rw [he]
  rw [sum_sub_distrib,hz,sub_zero]
  simp

theorem noise_total_abs (D : S → S → ℝ) (hz : ∀ i, (∑ j, D i j) = 0)
    (hn : ∀ i, 0 ≤ D i i) (ho : ∀ i j, i ≠ j → D i j ≤ 0) :
    (∑ i, ∑ j, |D i j|) = 2 * ∑ i, D i i := by
  rw [mul_sum]
  exact sum_congr rfl fun i _ => noise_row_abs D i (hz i) (hn i) (ho i)

#print axioms noise_row_abs
#print axioms noise_total_abs
end Paper1.Closure
end
