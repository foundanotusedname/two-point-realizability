import Pilot.Paper1Phase.RankPhaseLift
import Pilot.Paper1Phase.RankPhaseCounts

/-! The line coefficients of the lifted field are the convolution with
triangular weights. Each pair of residues occurs with the correct count. -/
open Paper1Full.Resampling Paper1.Closure Paper1.Boxes Paper1.Boxes.OldGroups Finset
open scoped Classical
noncomputable section
namespace Paper1.RankPhase
set_option maxHeartbeats 1000000
variable {d m : ℕ} {φ : ℝ} {D : Grid d → ℝ}

def along (i : Fin d) (k : ℤ) : Grid d := fun j => if j = i then k else 0

theorem along_eval (i : Fin d) (k : ℤ) : along i k i = k := by simp [along]

theorem along_axis (i : Fin d) (k : ℕ) : along i k = k • axis d i.val := by
  funext j; by_cases e : j = i <;> simp [e,along,axis_eval]

theorem along_coarse (i : Fin d) (a : Fin m) (k : ℤ) :
    coarse i a (along i k) = along i ((k+a.val)/(m:ℤ)) := by
  funext j; by_cases e : j = i <;> simp [e,along,coarse]

theorem quot_count (hm : 0 < m) (k z : ℤ) :
    (∑ a : Fin m, if (k+a.val)/(m:ℤ) = z then (1:ℝ) else 0) =
      m * sideWeight m (k-m*z) := by
  have hp : (0:ℤ) < m := by exact_mod_cast hm
  rw [← digit_count hm]
  apply sum_congr rfl
  intro a _
  have hw (b : Fin m) (hb : (b.val:ℤ)-a.val = k-m*z) :
      (k+a.val)/(m:ℤ) = z ∧ (k+a.val)%(m:ℤ) = b.val :=
    (Int.ediv_emod_unique hp).mpr ⟨by linarith,by omega,by omega⟩
  by_cases hz : (k+a.val)/(m:ℤ) = z
  · let b : Fin m := ⟨((k+a.val)%(m:ℤ)).toNat,by
      have h := Int.emod_lt_of_pos (k+a.val) hp; omega⟩
    have he : ((b.val):ℤ) = (k+a.val)%(m:ℤ) := Int.toNat_of_nonneg (Int.emod_nonneg _ hp.ne')
    rw [if_pos hz,sum_eq_single b]
    · have hx := Int.emod_add_ediv (k+a.val) (m:ℤ)
      rw [hz] at hx
      rw [if_pos (by linarith : (b.val:ℤ)-a.val = k-m*z)]
    · intro c _ hc
      exact if_neg (fun h => hc (Fin.ext (by exact_mod_cast (hw c h).2.symm.trans he.symm)))
    · simp
  · rw [if_neg hz]
    exact (sum_eq_zero fun b _ => if_neg fun hh => hz (hw b hh).1).symm

theorem line_convolution (i : Fin d) (hm : 0 < m) {A : Finset ℤ}
    (hs : ∀ z, z ∉ A → D (along i z) = 0) (k : ℤ) :
    liftKernel i m D (along i k) = ∑ z ∈ A, D (along i z) * sideWeight m (k-m*z) := by
  have he (a : Fin m) : D (coarse i a (along i k)) =
      ∑ z ∈ A, D (along i z) * (if (k+a.val)/(m:ℤ) = z then (1:ℝ) else 0) := by
    rw [along_coarse]
    simp only [mul_ite,mul_one,mul_zero,sum_ite_eq]
    split
    · rfl
    · exact hs _ ‹_›
  unfold liftKernel
  simp_rw [he]
  rw [sum_comm,mul_sum]
  apply sum_congr rfl
  intro z _
  rw [← mul_sum,quot_count hm]
  have hm' : (m:ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hm.ne'
  field_simp
  ring

#print axioms along_eval
#print axioms along_axis
#print axioms along_coarse
#print axioms quot_count
#print axioms line_convolution
end Paper1.RankPhase
end
