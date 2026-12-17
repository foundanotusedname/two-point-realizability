import Pilot.Paper1Closure.Cyclic
import Pilot.Paper1Closure.CorrectionMean

/-! A uniform common cyclic shift after count correction. -/
open Paper1.Boxes Finset
noncomputable section
namespace Paper1.Closure
variable {d n k : ℕ} [NeZero n]

def translateSet (t : Site d n) (X : Finset (Site d n)) := (Equiv.addRight t).finsetCongr X

theorem translate_card (t : Site d n) (X : Finset (Site d n)) :
    (translateSet t X).card = X.card := by simp [translateSet,Equiv.finsetCongr_apply]

theorem translate_occ (t i : Site d n) (X : Finset (Site d n)) :
    occ (i+t) (translateSet t X) = occ i X := move_occ (Equiv.addRight t) X i

def shiftLaw (X : Finset (Site d n)) (Y : Finset (Site d n)) : ℝ :=
  (∑ t : Site d n, if translateSet t X = Y then (1:ℝ) else 0) / (n:ℝ)^d

theorem shift_expected (X : Finset (Site d n)) (g : Finset (Site d n) → ℝ) :
    avg (shiftLaw X) g = (∑ t, g (translateSet t X)) / (n:ℝ)^d := by
  unfold avg shiftLaw
  simp_rw [div_mul_eq_mul_div,← sum_div,sum_mul]
  rw [sum_comm]
  simp [ite_mul]

theorem shifted_marginal (X : Finset (Site d n)) (i : Site d n) :
    avg (shiftLaw X) (occ i) = X.card / (n:ℝ)^d := by
  have he (t : Site d n) : occ i (translateSet t X) = occ (i-t) X := by
    simpa using translate_occ t (i-t) X
  rw [shift_expected]
  simp_rw [he]
  have hh : (∑ t : Site d n, occ (i-t) X) = ∑ j, occ j X :=
    Fintype.sum_equiv (Equiv.subLeft i) _ _ fun _ => rfl
  have hf : univ.filter (fun j => j ∈ X) = X := by ext; simp
  rw [hh]
  simp [occ,← sum_filter,hf]

theorem shift_legal (X : Finset (Site d n)) :
    Legal X.card (X.card / (n:ℝ)^d) (shiftLaw X) := by
  refine ⟨fun Y => ?_,fun Y h => ?_,?_,shifted_marginal X⟩
  · exact div_nonneg (sum_nonneg fun _ _ => by split <;> norm_num) (by positivity)
  · have hh (t : Site d n) : translateSet t X ≠ Y := fun he => h (he ▸ translate_card t X)
    simp [shiftLaw,hh]
  · have hn0 : 0 < n := Nat.pos_of_ne_zero (NeZero.ne n)
    rw [shift_expected,sum_const,card_univ,nsmul_eq_mul,mul_one]
    rw [show Fintype.card (Site d n) = n^d by simp [Site,Fintype.card_fun],Nat.cast_pow]
    exact div_self (by positivity)

def correctedLaw (X : Finset (Site d n)) (k : ℕ) (Y : Finset (Site d n)) : ℝ :=
  avg (editLaw X k) (fun U => shiftLaw (correct X k U) Y)

theorem corrected_avg (X : Finset (Site d n)) (k : ℕ) (g : Finset (Site d n) → ℝ) :
    avg (correctedLaw X k) g = avg (editLaw X k) (fun U => avg (shiftLaw (correct X k U)) g) := by
  unfold correctedLaw avg
  simp_rw [sum_mul,mul_sum,mul_assoc]
  rw [sum_comm]

theorem corrected_legal (X : Finset (Site d n)) (hk : k ≤ Fintype.card (Site d n)) :
    Legal k ((k:ℝ)/(n:ℝ)^d) (correctedLaw X k) := by
  obtain ⟨hp,hm,hs⟩ := edit_probability X hk
  refine ⟨fun Y => ?_,fun Y h => ?_,?_,fun i => ?_⟩
  · exact sum_nonneg fun U _ => mul_nonneg (hp U) ((shift_legal _).1 Y)
  · apply sum_eq_zero
    intro U _
    by_cases he : editLaw X k U = 0
    · exact mul_eq_zero_of_left he _
    · exact mul_eq_zero_of_right _ ((shift_legal (correct X k U)).2.1 Y (by rw [hs U he];exact h))
  · rw [corrected_avg]
    simp_rw [fun Z => (shift_legal Z).2.2.1]
    exact hm
  · rw [corrected_avg]
    calc
      _ = avg (editLaw X k) (fun _ => 1) * ((k:ℝ)/(n:ℝ)^d) := by
        unfold avg
        rw [sum_mul]
        refine sum_congr rfl fun U _ => ?_
        by_cases he : editLaw X k U = 0
        · simp [he]
        · dsimp only
          rw [show (∑ Y, shiftLaw (correct X k U) Y * occ i Y) = _ from shifted_marginal _ i,hs U he,mul_one]
      _ = _ := by rw [hm,one_mul]

#print axioms translateSet
#print axioms translate_card
#print axioms translate_occ
#print axioms shiftLaw
#print axioms shift_expected
#print axioms shifted_marginal
#print axioms shift_legal
#print axioms correctedLaw
#print axioms corrected_avg
#print axioms corrected_legal
end Paper1.Closure
end
