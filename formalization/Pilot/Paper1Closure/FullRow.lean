import Pilot.Paper1Closure.RealBoxLaw

/-! Fixed counts make the conditional same-box row sum computable before
we know any individual off-diagonal entry. This holds for corrected boxes,
even if their internal covariance has mixed signs. -/
open Paper1.Boxes Paper1Full.Resampling Finset MeasureTheory
noncomputable section
namespace Paper1.Closure
variable {d n : ℕ} [NeZero n] {μ : Measure (Field d)}

omit [NeZero n] in
theorem centered_fixed_pair {k : ℕ} {q : ℝ} {p : Finset (Site d n) → ℝ}
    (hp : Legal k q p) (φ : ℝ) (i j : Site d n) :
    avg p (fun X => pairMatrix φ X i j) =
      avg p (fun X => occ i X * occ j X) - φ*q - φ*q + φ^2 := by
  calc
    _ = avg p (fun X => occ i X * occ j X) - φ * avg p (occ i) - φ * avg p (occ j) +
        φ^2 * avg p (fun _ => 1) := by
      unfold avg pairMatrix
      rw [mul_sum,mul_sum,mul_sum,← sum_sub_distrib,← sum_sub_distrib,← sum_add_distrib]
      exact sum_congr rfl fun X _ => by ring
    _ = _ := by rw [hp.2.2.2 i,hp.2.2.2 j,hp.2.2.1,mul_one]

theorem centered_fixed_row {k : ℕ} {p : Finset (Site d n) → ℝ}
    (hp : Legal k ((k:ℝ)/(n:ℝ)^d) p) (φ : ℝ) (i : Site d n) :
    (∑ j, avg p (fun X => pairMatrix φ X i j)) = ((k:ℝ)-φ*(n:ℝ)^d)^2/(n:ℝ)^d := by
  have hn : 0 < n := Nat.pos_of_ne_zero (NeZero.ne n)
  have hN : (0:ℝ) < (n:ℝ)^d := by positivity
  have hS : Fintype.card (Site d n) = n^d := by simp [Site,Fintype.card_fun]
  simp_rw [centered_fixed_pair hp]
  rw [sum_add_distrib,sum_sub_distrib,sum_sub_distrib,pair_row hp]
  simp only [sum_const,card_univ,hS,nsmul_eq_mul,Nat.cast_pow]
  field_simp
  ring

theorem full_inside_sum (μ : Measure (Field d)) [IsProbabilityMeasure μ]
    {φ b : ℝ} {p : Fin (n^d+1) → ℝ}
    (h2 : weighted p (fun k => ((k.val:ℝ)-φ*(n:ℝ)^d)^2) = b/12) (i : Site d n) :
    (∑ j, weighted p (fun k => avg (fixedLaw μ n k.val) (fun X => pairMatrix φ X i j))) =
      b / (12*(n:ℝ)^d) := by
  rw [weighted_sum p (fun k j => avg (fixedLaw μ n k.val) (fun X => pairMatrix φ X i j))]
  simp_rw [fun k : Fin (n^d+1) => centered_fixed_row (law_all_counts μ n k) φ i]
  have hh : weighted p (fun k => ((k.val:ℝ)-φ*(n:ℝ)^d)^2/(n:ℝ)^d) =
      weighted p (fun k => ((k.val:ℝ)-φ*(n:ℝ)^d)^2)/(n:ℝ)^d := by
    simp only [weighted,← mul_div_assoc,← sum_div]
  rw [hh,h2,div_div]

#print axioms centered_fixed_pair
#print axioms centered_fixed_row
#print axioms full_inside_sum
end Paper1.Closure
end
