import Pilot.Paper1Closure.NoiseMass

/-! Uniform sampling without replacement, including the empty and singleton pools. -/
open Paper1.Boxes Finset
noncomputable section
namespace Paper1.Closure
variable {S : Type} [Fintype S] [DecidableEq S] {k : ℕ}

def selectionCov (k : ℕ) (i j : S) : ℝ :=
  avg (uniform k) (fun X => occ i X * occ j X) - ((k:ℝ) / Fintype.card S)^2

theorem selection_legal (hk : k ≤ Fintype.card S) :
    Legal k ((k:ℝ) / Fintype.card S) (uniform k : Finset S → ℝ) := by
  by_cases h : 0 < Fintype.card S
  · exact uniform_legal hk h
  have h0 : Fintype.card S = 0 := by omega
  haveI : IsEmpty S := Fintype.card_eq_zero_iff.mp h0
  have hk0 : k = 0 := by omega
  subst k
  refine ⟨fun X => ?_,fun X hX => if_neg hX,?_,fun i => isEmptyElim i⟩
  · unfold uniform
    split <;> positivity
  · have hm (X : Finset S) : X = ∅ := by ext i; exact isEmptyElim i
    unfold avg
    rw [sum_eq_single (∅ : Finset S)]
    · rw [uniform,if_pos card_empty,Nat.choose_zero_right,Nat.cast_one,inv_one,one_mul]
    · intro X _ hn
      exact False.elim (hn (hm X))
    · exact fun h => False.elim (h (mem_univ _))

theorem selection_diagonal (hk : k ≤ Fintype.card S) (i : S) :
    selectionCov k i i = ((k:ℝ) / Fintype.card S) * (1 - (k:ℝ) / Fintype.card S) := by
  have he : (fun X => occ i X * occ i X) = occ i := by
    funext X
    unfold occ
    split <;> norm_num
  rw [selectionCov,he,(selection_legal hk).2.2.2 i]
  ring

theorem selection_zero_row (hk : k ≤ Fintype.card S) (i : S) :
    (∑ j, selectionCov k i j) = 0 := by
  have hpos : 0 < Fintype.card S := Fintype.card_pos_iff.mpr ⟨i⟩
  have hne : (Fintype.card S:ℝ) ≠ 0 := by exact_mod_cast hpos.ne'
  unfold selectionCov
  rw [sum_sub_distrib,pair_row (selection_legal hk),sum_const,card_univ,nsmul_eq_mul]
  field_simp
  ring

omit [DecidableEq S] in
theorem selection_range (hk : k ≤ Fintype.card S) :
    0 ≤ (k:ℝ) / Fintype.card S ∧ (k:ℝ) / Fintype.card S ≤ 1 := by
  refine ⟨by positivity,?_⟩
  by_cases hp : 0 < Fintype.card S
  · exact (div_le_one (by exact_mod_cast hp : (0:ℝ) < Fintype.card S)).mpr (by exact_mod_cast hk)
  · simp [show Fintype.card S = 0 by omega]

theorem selection_offdiag (hk : k ≤ Fintype.card S) (i j : S) (hij : i ≠ j) :
    selectionCov k i j ≤ 0 := by
  have h2 : 2 ≤ Fintype.card S := by
    have hc := card_le_univ ({i,j} : Finset S)
    simpa [hij] using hc
  have h2' : (2:ℝ) ≤ Fintype.card S := by exact_mod_cast h2
  obtain ⟨hp,hq⟩ := selection_range hk
  rw [selectionCov,uniform_pair_cov hk h2 hij]
  exact div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (mul_nonneg hp (sub_nonneg.mpr hq)))
    (by linarith)

theorem selection_noise_bound (hk : k ≤ Fintype.card S) :
    (∑ i : S, ∑ j, |selectionCov k i j|) ≤ 2 * (k:ℝ) := by
  obtain ⟨hp,hq⟩ := selection_range hk
  have hd (i : S) : 0 ≤ selectionCov k i i := by
    rw [selection_diagonal hk i]
    exact mul_nonneg hp (sub_nonneg.mpr hq)
  rw [noise_total_abs _ (selection_zero_row hk) hd (selection_offdiag hk)]
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  calc
    _ ≤ ∑ _i : S, (k:ℝ) / Fintype.card S := by
      refine sum_le_sum fun i _ => ?_
      rw [selection_diagonal hk i]
      exact mul_le_of_le_one_right hp (by linarith)
    _ ≤ (k:ℝ) := by
      rw [sum_const,card_univ,nsmul_eq_mul]
      rcases (Nat.zero_le (Fintype.card S)).eq_or_lt with e | h
      · rw [← e]
        simp
      · have hn : (Fintype.card S:ℝ) ≠ 0 := by exact_mod_cast h.ne'
        exact le_of_eq (mul_div_cancel₀ _ hn)

#print axioms selectionCov
#print axioms selection_legal
#print axioms selection_diagonal
#print axioms selection_zero_row
#print axioms selection_range
#print axioms selection_offdiag
#print axioms selection_noise_bound
end Paper1.Closure
end
